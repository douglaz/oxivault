//! Files on a card that may say anything, change between two reads, or stop at any block.
//!
//! [`everything`] reads a card a second time, straight from the format's rules and without the signer's code.
//! What the signer lists and reads must be that. A new file must be there as a whole or not at all, and
//! everything that was there before must stay as it was.

use crate::disk::{Disk, FORMATTED, LONG};
use crate::input::Input;
use fatfs::FatType;
use oxivault_signer_card::{list, read, save};
use oxivault_signer_files::{Volume, BLOCK};
use oxivault_signer_screen::{psbt_name, File, FileError, Files, Name, LARGEST};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::rc::Rc;

/// No step may look at more blocks than this: eight times a folder without an end and a whole table.
const MOST: usize = 80_000;

#[derive(Clone, PartialEq, Eq)]
pub struct Entry {
    pub place: u32,
    raw: [u8; 32],
    folder: bool,
    /// Nothing if the size is more than there is.
    pub content: Option<Rc<Vec<u8>>>,
}

impl std::fmt::Debug for Entry {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        let content = self
            .content
            .as_ref()
            .map(|c| (c.len(), &c[..c.len().min(8)]));
        write!(
            f,
            "{} {:?} {content:?}",
            self.place,
            self.raw.escape_ascii().to_string()
        )
    }
}

struct Layout {
    start: u32,
    fat: u32,
    width: usize,
    clusters: u32,
    per_cluster: u32,
    data: u32,
    /// The blocks of the topmost folder, or its first cluster.
    fixed: std::ops::Range<u32>,
    root: Option<u32>,
}

fn number(bytes: &[u8], at: usize, length: usize) -> u32 {
    (0..length).fold(0, |n, i| n | (bytes[at + i] as u32) << (8 * i))
}

/// Microsoft's FAT32 File System Specification, "FAT Type Determination" and "Boot Sector".
fn layout(disk: &Disk) -> Option<Layout> {
    let mut start = 0;
    let mut boot = disk.get(0)?;
    let plausible = |b: &[u8]| {
        number(b, 11, 2) == 512
            && number(b, 14, 2) != 0
            && b[13].count_ones() == 1
            && matches!(b[16], 1 | 2)
    };
    if !plausible(&boot) {
        let part = (0..4).map(|i| 446 + 16 * i).find(|p| {
            matches!(boot[p + 4], 1 | 4 | 6 | 0x0b | 0x0c | 0x0e) && number(&boot, p + 8, 4) != 0
        })?;
        start = number(&boot, part + 8, 4);
        boot = disk.get(start)?;
        if !plausible(&boot) {
            return None;
        }
    }
    let either = |a, b| if a != 0 { a } else { b };
    let fat = start as u64 + number(&boot, 14, 2) as u64;
    let size = either(number(&boot, 22, 2), number(&boot, 36, 4)) as u64;
    let fixed = fat + size * boot[16] as u64;
    let data = fixed + (number(&boot, 17, 2) as u64).div_ceil(16);
    let end = start as u64 + either(number(&boot, 19, 2), number(&boot, 32, 4)) as u64;
    let per_cluster = boot[13] as u32;
    let clusters = (end.checked_sub(data)? / per_cluster as u64) as u32;
    let width = match clusters {
        0..=4084 => 12,
        4085..=65_524 => 16,
        _ => 32,
    };
    Some(Layout {
        start,
        fat: fat as u32,
        width,
        clusters,
        per_cluster,
        data: data as u32,
        fixed: fixed as u32..data as u32,
        root: (width == 32).then(|| number(&boot, 44, 4)),
    })
}

impl Layout {
    fn first(&self, cluster: u32) -> Option<u32> {
        (cluster >= 2 && cluster - 2 < self.clusters)
            .then(|| self.data + (cluster - 2) * self.per_cluster)
    }

    /// `Err` if the table cannot be read there.
    fn after(&self, disk: &Disk, cluster: u32) -> Result<u32, ()> {
        let bit = cluster as usize * self.width;
        let byte = |i: usize| {
            let block = disk.get(self.fat + (i / BLOCK) as u32);
            block.map(|b| b[i % BLOCK] as u32).ok_or(())
        };
        let mut value = 0;
        for i in 0..self.width.div_ceil(8) {
            value |= byte(bit / 8 + i)? << (8 * i);
        }
        Ok(match self.width {
            12 => value >> (bit % 8) & 0xfff,
            16 => value,
            _ => value & 0x0fff_ffff,
        })
    }

    /// The blocks of a chain, up to `most`. Nothing if one of them or its place in the table is not there.
    fn chain(&self, disk: &Disk, first: u32, most: usize) -> (Vec<u32>, bool) {
        let mut blocks = vec![];
        let mut next = self.first(first);
        let mut cluster = first;
        // One that goes round names more clusters than the card has. No file is that long.
        for _ in 0..=self.clusters {
            let Some(start) = next else { break };
            for block in start..start + self.per_cluster {
                if blocks.len() == most {
                    return (blocks, true);
                }
                if disk.get(block).is_none() {
                    return (blocks, false);
                }
                blocks.push(block);
            }
            if blocks.len() == most {
                return (blocks, true);
            }
            let Ok(after) = self.after(disk, cluster) else {
                return (blocks, false);
            };
            cluster = after;
            next = self.first(after);
        }
        (blocks, true)
    }
}

/// Every file and folder in the topmost folder. Nothing if the card cannot be read to the folder's end.
pub fn everything(disk: &Disk) -> Option<Vec<Entry>> {
    let layout = layout(disk)?;
    let (blocks, whole) = match layout.root {
        Some(root) => {
            layout.first(root)?;
            layout.chain(disk, root, 4096)
        }
        None => (layout.fixed.clone().take(4096).collect(), true),
    };
    let mut entries = vec![];
    // A folder without an end names the same files again and again.
    let mut known = BTreeMap::new();
    for (i, number) in blocks.iter().enumerate() {
        for (j, raw) in disk.get(*number)?.as_chunks::<32>().0.iter().enumerate() {
            if raw[0] == 0 {
                return Some(entries);
            }
            if raw[0] == 0xe5 || raw[11] & 0x3f == 0x0f || raw[11] & 8 != 0 {
                continue;
            }
            let size = self::number(raw, 28, 4) as usize;
            let folder = raw[11] & 0x10 != 0;
            let first = self::number(raw, 20, 2) << 16 | self::number(raw, 26, 2);
            let content = || {
                let (blocks, _) = layout.chain(disk, first, size.div_ceil(BLOCK));
                let all = blocks.iter().flat_map(|b| disk.get(*b).unwrap());
                let content: Vec<u8> = all.take(size).collect();
                (content.len() == size).then(|| Rc::new(content))
            };
            let read = !folder && size <= LARGEST + 109 * 64;
            entries.push(Entry {
                place: (16 * i + j) as u32,
                raw: *raw,
                folder,
                content: read
                    .then(|| known.entry((first, size)).or_insert_with(content).clone())
                    .flatten(),
            });
        }
    }
    whole.then_some(entries)
}

/// The names by their places, from the signer's reader.
pub fn names(disk: &Disk) -> BTreeMap<u32, String> {
    let mut disk = disk.calm();
    let mut names = BTreeMap::new();
    if let Ok(volume) = Volume::open(&mut disk) {
        let _ = volume.each(&mut disk, |entry| {
            names.insert(entry.place, entry.name().map(char::from).collect());
            false
        });
    }
    names
}

/// Files that another library puts on the card, or takes away.
pub fn change(disk: &mut Disk, input: &mut Input) {
    for _ in 0..input.below(4) {
        let choice = input.byte();
        let length = 1 + input.below(20);
        let letters = input.bytes(length).iter().map(|b| (b'a' + b % 26) as char);
        let name = letters.collect::<String>() + [".psbt", ".PSB", "", ".DFU"][choice as usize % 4];
        let size = input.half() as usize % 9000;
        let disk = disk.library();
        let root = disk.root_dir();
        if choice & 0x80 != 0 {
            let _ = root.remove([LONG, "notes.txt", "PAY.PSB"][choice as usize % 3]);
        } else if let Ok(mut file) = root.create_file(&name) {
            file.write_all(&vec![choice; size]).unwrap();
        }
    }
}

fn a_name(input: &mut Input) -> Name {
    let fixed = [LONG, "NOTES.TXT", "pay-signed.psbt", "folder"];
    let choice = input.below(8);
    let mut name = Name::new();
    if let Some(fixed) = fixed.get(choice) {
        fixed.bytes().for_each(|b| {
            name.push(b);
        });
        return name;
    }
    let length = input.below(60);
    for &byte in input.bytes(length) {
        // As the program makes them.
        let letter = b' ' + byte % 95;
        let bad = b"\"*/:<>?\\|".contains(&letter);
        name.push(if bad { b'_' } else { letter });
    }
    b".psbt".iter().for_each(|b| {
        name.push(*b);
    });
    name
}

fn bounded(disk: &mut Disk, what: &str) {
    let accesses = std::mem::take(&mut disk.accesses);
    assert!(accesses <= MOST, "{what} looked at {accesses} blocks");
}

pub fn run(bytes: &[u8]) {
    let mut input = Input::new(bytes);
    let mut disk = Disk::new(&FORMATTED[input.below(FORMATTED.len())]);
    change(&mut disk, &mut input);
    let damages = input.below(9);
    for _ in 0..damages {
        disk.damage(&mut input);
    }
    match input.below(4) {
        0 => unsteady(disk, &mut input),
        _ => {
            reads(&disk);
            writes(&disk, &mut input, damages == 0);
        }
    }
}

/// What the signer lists and reads is what is there.
fn reads(disk: &Disk) {
    let mut disk = disk.calm();
    let expected = everything(&disk);
    let volume = Volume::open(&mut disk);
    let (Ok(volume), Some(expected)) = (&volume, &expected) else {
        // The second reader has no opinion about whether a boot block is good enough.
        if let Ok(volume) = &volume {
            assert!(list(&mut disk, volume, &mut Files::new()).is_err());
        }
        return bounded(&mut disk, "opening");
    };
    let mut files = Files::new();
    assert_eq!(list(&mut disk, volume, &mut files), Ok(()));
    bounded(&mut disk, "listing");
    let names = names(&disk);
    let is_file = expected.iter().filter(|e| !e.folder).map(|e| e.place);
    assert!(
        is_file.eq(names.keys().copied()),
        "not the files of the folder"
    );
    let listed = |name: &&String| psbt_name(name.chars()).is_some();
    let count = names.values().filter(listed).count();
    assert_eq!(files.all().len(), count.min(Files::MOST));
    assert_eq!(files.more(), count > Files::MOST);
    let mut memory = vec![0; LARGEST];
    for file in files.all().iter().take(8) {
        let entry = expected.iter().find(|e| e.place == file.place).unwrap();
        let result = read(&mut disk, volume, file, &mut memory);
        bounded(&mut disk, "reading");
        let size = number(&entry.raw, 28, 4) as usize;
        match (&entry.content, result) {
            (Some(content), Ok(length)) => assert!(memory[..length] == content[..], "other bytes"),
            (_, Err(FileError::TooLarge)) => assert!(size > LARGEST),
            (None, Err(FileError::Broken)) => assert!(size <= LARGEST),
            (content, result) => panic!("{:?} but {result:?}", content.as_ref().map(|c| c.len())),
        }
    }
}

/// A new file, on a card that works, loses the power, or keeps something wrong.
fn writes(before: &Disk, input: &mut Input, healthy: bool) {
    let mut disk = before.calm();
    let Ok(volume) = Volume::open(&mut disk) else {
        return;
    };
    let name = a_name(input);
    let length = match input.below(8) {
        0 => 0,
        1 => LARGEST + 109 * 64,
        2 => 512 * input.below(32),
        _ => input.half() as usize % 8000,
    };
    let content: Vec<u8> = (0..length).map(|i| (i * 7 + i / 251 + 1) as u8).collect();
    let trouble = input.below(4);
    if trouble == 1 || trouble == 2 {
        disk.torn = Some((input.below(256), input.below(BLOCK + 1), trouble == 1));
    } else if trouble == 3 {
        let at = input.half() as usize % 1500;
        disk.fails = at..at + input.below(20);
    }
    disk.accesses = 0;
    let result = save(&mut disk, &volume, &name, &content);
    let spoiled = trouble != 0;
    bounded(&mut disk, "writing");
    let after = disk.calm();
    if let Some(layout) = layout(before) {
        // The note about free clusters is before the tables, and nothing else that may change.
        let end = layout.data + layout.clusters * layout.per_cluster;
        let fine = |b: &u32| (layout.start + 1..end).contains(b);
        assert!(
            disk.written.iter().all(fine),
            "written beside the volume: {:?}",
            disk.written
        );
    }

    let Some(old) = everything(before) else {
        assert!(result.is_err(), "a file in a folder that cannot be read");
        assert!(disk.written.is_empty());
        return;
    };
    let new = everything(&after).expect("the folder can no longer be read");
    let old_names = names(before);
    let new_names = names(&after);
    // Both are in the order of their places.
    let at = |list: &[Entry], place| list.binary_search_by_key(&place, |e| e.place).ok();
    let mut added: Vec<_> = new.iter().filter(|e| at(&old, e.place).is_none()).collect();
    // If the clusters of a damaged folder go round in a circle, the same entry comes again and again.
    added.dedup_by_key(|e| e.raw);
    for entry in &old {
        let now = at(&new, entry.place).map(|i| &new[i]);
        let same = now.is_some_and(|now| now.raw == entry.raw);
        if now != Some(entry) && !(same && goes_through_folder(before, entry)) {
            let written = &disk.written;
            panic!("another file has changed: {result:?}, {written:?}\n{entry:?}\n{now:?}");
        }
        assert_eq!(old_names.get(&entry.place), new_names.get(&entry.place));
    }
    // Only when the power goes at the last writes, the file may be there without the answer that it is.
    match (&result, added.pop()) {
        (_, Some(entry)) if result.is_ok() || spoiled => {
            assert_eq!(new_names[&entry.place].as_bytes(), name.as_bytes());
            assert!(
                entry.content.as_deref() == Some(&content),
                "a part of a file"
            );
        }
        (Err(_), None) => {}
        (_, there) => panic!("{result:?}, and it is there: {}", there.is_some()),
    }
    assert!(added.is_empty());
    let same = |n: &&String| n.as_bytes().eq_ignore_ascii_case(name.as_bytes());
    let called_so = new
        .iter()
        .filter(|e| new_names.get(&e.place).is_some_and(|n| same(&n)));
    let called_so: BTreeSet<_> = called_so.map(|e| e.raw).collect();
    assert!(called_so.len() <= 1 || old_names.values().any(|n| same(&n)));
    if result == Err(FileError::Exists) {
        assert!(disk.written.is_empty());
    }
    // Another library agrees, if it can be asked.
    if healthy && !spoiled {
        library_agrees(after, &new, &new_names);
        let expected = matches!(before.base.kind, FatType::Fat12);
        assert_eq!(result == Err(FileError::OnlyReading), expected);
    }
}

/// On a damaged card a cluster of a file may be one that the folder really uses. It changes when the folder does.
fn goes_through_folder(disk: &Disk, entry: &Entry) -> bool {
    let layout = layout(disk).unwrap();
    let first = number(&entry.raw, 26, 2) | number(&entry.raw, 20, 2) << 16;
    let size = number(&entry.raw, 28, 4) as usize;
    let (file, _) = layout.chain(disk, first, size.div_ceil(BLOCK));
    let Some(root) = layout.root else {
        return false;
    };
    let folder = layout.chain(disk, root, 4096).0;
    let ends = |block: &u32| disk.get(*block).unwrap().chunks(32).any(|e| e[0] == 0);
    let end = folder.iter().position(ends).unwrap_or(folder.len());
    let used = (end + 1).next_multiple_of(layout.per_cluster as usize);
    folder.iter().take(used).any(|block| file.contains(block))
}

fn library_agrees(mut disk: Disk, ours: &[Entry], names: &BTreeMap<u32, String>) {
    use std::io::Read;
    let mut theirs = BTreeMap::new();
    let library = disk.library();
    for entry in library.root_dir().iter() {
        let entry = entry.unwrap();
        if entry.is_file() {
            let mut content = vec![];
            entry.to_file().read_to_end(&mut content).unwrap();
            theirs.insert(entry.file_name(), content);
        }
    }
    let ours: BTreeMap<_, _> = ours
        .iter()
        .filter(|e| !e.folder)
        .map(|e| (names[&e.place].clone(), e.content.clone().unwrap().to_vec()))
        .collect();
    assert!(ours == theirs, "{:?} {:?}", ours.keys(), theirs.keys());
}

/// The card fails, or is another one, somewhere between looking for the files and the end of reading one.
/// The answer may be anything but a panic, too much work, or bytes that neither card has.
fn unsteady(mut disk: Disk, input: &mut Input) {
    if input.flag() {
        let mut other = Disk::new(&FORMATTED[input.below(FORMATTED.len())]);
        for _ in 0..input.below(5) {
            other.damage(input);
        }
        disk.swap = Some((input.half() as usize % 200, Box::new(other)));
    } else {
        let at = input.half() as usize % 200;
        disk.fails = at..at + input.below(20);
    }
    let Ok(volume) = Volume::open(&mut disk) else {
        return;
    };
    let mut files = Files::new();
    let listed = list(&mut disk, &volume, &mut files);
    bounded(&mut disk, "listing an unsteady card");
    if listed.is_err() {
        return;
    }
    let mut memory = vec![0; LARGEST];
    for file in files.all().iter().take(4) {
        let settled = disk.swap.is_none() && disk.fails.is_empty();
        // The device opens the card again for each file.
        let again = if input.flag() {
            Volume::open(&mut disk)
        } else {
            continue;
        };
        let Ok(again) = again else { return };
        let File { name, place } = *file;
        if let Ok(length) = read(&mut disk, &again, file, &mut memory) {
            assert!(length <= LARGEST);
            // The name is still the one that the user has chosen.
            if settled {
                let now = names(&disk);
                let now = now.get(&place).and_then(|n| psbt_name(n.chars()));
                assert_eq!(
                    now.map(|n| n.as_bytes().to_vec()),
                    Some(name.as_bytes().to_vec())
                );
            }
        }
        bounded(&mut disk, "reading an unsteady card");
    }
}
