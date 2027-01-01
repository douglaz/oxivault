//! New files on cards that another FAT library has formatted and reads back, with the power cut at every
//! single write.

use fatfs::{FatType, FileSystem, FormatVolumeOptions, FsOptions};
use oxivault_signer_files::{Block, Blocks, CardError, Store, Volume, WriteError, BLOCK};
use std::collections::BTreeMap;
use std::io::{Cursor, Read, Write};

type Contents = BTreeMap<String, Vec<u8>>;

#[derive(Clone)]
struct Card {
    bytes: Vec<u8>,
    /// So many blocks are still written.
    writes: usize,
    /// What comes to the card of the write after those, from its start.
    torn: usize,
    /// Which blocks were written.
    written: Vec<u32>,
    /// What was there before, so that a test can go back.
    before: Vec<(u32, Block)>,
    /// A block that keeps what it has, whatever is written.
    dead: Option<u32>,
    /// Of the write after so many, only this many bytes come to the card, but it goes on.
    spoiled: Option<(usize, usize)>,
}

impl Blocks for Card {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        let block = self.bytes.as_chunks().0.get(number as usize);
        *bytes = *block.ok_or(CardError::Broken)?;
        Ok(())
    }
}

impl Store for Card {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError> {
        let block = &mut self.bytes.as_chunks_mut::<BLOCK>().0[number as usize];
        self.before.push((number, *block));
        if self.writes == 0 {
            block[..self.torn].copy_from_slice(&bytes[..self.torn]);
            self.torn = 0;
            return Err(CardError::Missing);
        }
        self.writes -= 1;
        self.written.push(number);
        let kept = match self.spoiled {
            Some((write, kept)) if write == self.written.len() - 1 => kept,
            _ if self.dead == Some(number) => 0,
            _ => BLOCK,
        };
        block[..kept].copy_from_slice(&bytes[..kept]);
        Ok(())
    }
}

const OLD: [(&str, &[u8]); 3] = [
    ("notes.txt", b"keep this"),
    ("a much longer name than eight letters.psbt", &[7; 5000]),
    ("empty.txt", b""),
];

fn open(card: &mut Vec<u8>) -> FileSystem<Cursor<&mut Vec<u8>>> {
    FileSystem::new(Cursor::new(card), FsOptions::new()).unwrap()
}

impl Card {
    fn new(kind: FatType, blocks: usize) -> Self {
        let mut bytes = vec![0; blocks * BLOCK];
        let options = FormatVolumeOptions::new()
            .fat_type(kind)
            .bytes_per_cluster(512);
        fatfs::format_volume(Cursor::new(&mut bytes), options).unwrap();
        let mut card = Card {
            bytes,
            writes: usize::MAX,
            torn: 0,
            written: vec![],
            before: vec![],
            dead: None,
            spoiled: None,
        };
        for (name, content) in OLD {
            card.put(name, content);
        }
        card
    }

    fn put(&mut self, name: &str, content: &[u8]) {
        let disk = open(&mut self.bytes);
        let mut file = disk.root_dir().create_file(name).unwrap();
        file.write_all(content).unwrap();
    }

    fn remove(&mut self, name: &str) {
        open(&mut self.bytes).root_dir().remove(name).unwrap();
    }

    fn create(&mut self, name: &str, content: &[u8]) -> Result<(), WriteError> {
        let volume = Volume::open(self)?;
        volume.create(self, name.as_bytes(), content)
    }

    /// Takes all writes back since the last time.
    fn undo(&mut self) {
        while let Some((number, block)) = self.before.pop() {
            self.bytes.as_chunks_mut().0[number as usize] = block;
        }
        self.written.clear();
        self.writes = usize::MAX;
        self.spoiled = None;
    }

    /// Some formatters leave old bytes behind the end of the folder. Here they are whole entries of files.
    fn old_bytes_behind_the_end(&mut self) {
        let old: [u8; 32] = std::array::from_fn(|i| *b"OLD     PSB".get(i).unwrap_or(&b' '));
        let names = self.bytes.windows(11).position(|w| w == b"NOTES   TXT");
        let folder = names.unwrap() / BLOCK * BLOCK;
        let end = (folder..).step_by(32).find(|&i| self.bytes[i] == 0);
        let end = end.unwrap();
        // The folder of FAT16 has 32 blocks. On FAT32 the next one may be somebody's content.
        let fixed = self.bytes[17..19] != [0, 0];
        let last = if fixed {
            folder + 32 * BLOCK
        } else {
            end.next_multiple_of(BLOCK)
        };
        self.bytes[end + 1..end + 32].fill(b'Z');
        for at in (end + 32..last).step_by(32) {
            self.bytes[at..at + 32].copy_from_slice(&old);
        }
    }

    /// Everything on the card, as the other library sees it.
    fn contents(&mut self) -> Contents {
        let disk = open(&mut self.bytes);
        let mut all = Contents::new();
        for entry in disk.root_dir().iter() {
            let entry = entry.unwrap();
            let mut content = vec![];
            if entry.is_file() {
                entry.to_file().read_to_end(&mut content).unwrap();
            }
            assert_eq!(all.insert(entry.file_name(), content), None, "twice");
        }
        all
    }

    /// The same by the reader of this crate.
    fn ours(&mut self) -> Contents {
        let volume = Volume::open(self).unwrap();
        let mut found = vec![];
        let look = |entry: &oxivault_signer_files::Entry<'_>| {
            let name = String::from_utf8(entry.name().collect()).unwrap();
            found.push((name, entry.file()));
            false
        };
        volume.each(self, look).unwrap();
        let contents = found.into_iter().map(|(name, file)| {
            let mut reader = volume.read(&file);
            let mut content = vec![];
            let mut block = [0; BLOCK];
            while content.len() < file.size as usize {
                assert!(reader.next(&volume, self, &mut block).unwrap());
                content.extend(block);
            }
            content.truncate(file.size as usize);
            (name, content)
        });
        contents.collect()
    }

    /// What can be read of each file, however damaged the card is.
    fn readable(&mut self) -> Vec<Vec<u8>> {
        let volume = Volume::open(self).unwrap();
        let mut files = vec![];
        volume
            .each(self, |entry| {
                files.push(entry.file());
                false
            })
            .unwrap();
        let mut block = [0; BLOCK];
        let mut read = |file: oxivault_signer_files::File| {
            let mut reader = volume.read(&file);
            let mut content = vec![];
            while content.len() < file.size as usize
                && reader.next(&volume, self, &mut block).unwrap()
            {
                content.extend(block);
            }
            content.truncate(file.size as usize);
            content
        };
        files.into_iter().map(&mut read).collect()
    }

    /// The number of free clusters as the card notes it, and as it is.
    fn free(&self) -> (u32, u32) {
        let mut bytes = self.bytes.clone();
        let noted = open(&mut bytes).stats().unwrap().free_clusters();
        // Without the note, the library counts.
        let notes = BLOCK * bytes[48] as usize;
        bytes[notes + 488..notes + 492].fill(0xff);
        let counted = open(&mut bytes).stats().unwrap().free_clusters();
        (noted, counted)
    }
}

fn cards() -> [Card; 2] {
    [
        Card::new(FatType::Fat16, 6000),
        Card::new(FatType::Fat32, 70_000),
    ]
}

fn content(length: usize) -> Vec<u8> {
    (0..length).map(|i| (i * i / 7 + i) as u8).collect()
}

#[test]
fn a_new_file_beside_the_old_ones() {
    for mut card in cards() {
        let mut expected = card.contents();
        assert_eq!(expected.len(), OLD.len());
        let names = [
            ("lunch-signed.psbt", 700),
            ("lunch-signed-2.psbt", 512),
            ("watch-1ddb040f-0.txt", 180),
            ("x", 1),
            ("nothing.psbt", 0),
            (
                "sixty-five-letters-is-the-longest-name-that-this-crate-writes.psbt",
                167_000,
            ),
        ];
        for (name, length) in names {
            card.create(&name[name.len().saturating_sub(65)..], &content(length))
                .unwrap();
            expected.insert(
                name[name.len().saturating_sub(65)..].into(),
                content(length),
            );
            assert_eq!(card.contents(), expected);
            assert_eq!(card.ours(), expected);
        }
        let (noted, counted) = card.free();
        assert_eq!(noted, counted);
        // The other library goes on with the card, and we after it.
        card.put("from elsewhere.psbt", &content(900));
        card.remove("lunch-signed.psbt");
        card.create("lunch-signed.psbt", &content(3000)).unwrap();
        expected.insert("from elsewhere.psbt".into(), content(900));
        expected.insert("lunch-signed.psbt".into(), content(3000));
        assert_eq!(card.contents(), expected);
    }
}

#[test]
fn never_over_another_file() {
    for mut card in cards() {
        open(&mut card.bytes)
            .root_dir()
            .create_dir("Folder.psbt")
            .unwrap();
        let before = card.bytes.clone();
        let short = "AMUCHL~1.PSB";
        for name in [OLD[1].0, "NOTES.TXT", "Empty.txt", "folder.PSBT", short] {
            assert_eq!(card.create(name, b"new"), Err(WriteError::Exists), "{name}");
        }
        assert!(card.bytes == before && card.written.is_empty());
    }
}

/// Every state in which the power can go, or in which one write goes wrong and the card works on. With more
/// and more entries in the folder, the new ones go over the end of a block, or up to it.
fn cut_everywhere(mut clean: Card, old_bytes: bool) {
    const NAME: &str = "lunch-signed.psbt";
    let new = content(2600);
    let mut points = 0;
    for filled in 0..16 {
        if filled > 0 {
            clean.put(&format!("F{filled}"), b"old");
        }
        let mut card = clean.clone();
        let old = card.contents();
        if old_bytes {
            card.old_bytes_behind_the_end();
            assert!(card.contents() == old);
        }
        let mut with_new = old.clone();
        with_new.insert(NAME.into(), new.clone());
        card.create(NAME, &new).unwrap();
        assert_eq!(card.contents(), with_new);
        let all = card.written.len();
        card.undo();
        let mut came = false;
        // In the middle of an entry, and behind the first byte of each.
        let ends = [0, 100, 352, 511].into_iter().chain((1..BLOCK).step_by(32));
        let ends: Vec<_> = ends.collect();
        for (writes, torn) in (0..all).flat_map(|w| ends.iter().map(move |t| (w, *t))) {
            (card.writes, card.torn) = (writes, torn);
            assert!(card.create(NAME, &new).is_err());
            let now = card.contents();
            assert!(now == old || now == with_new, "{filled} {writes} {torn}");
            // Once it is there, it stays there.
            assert!(!came || now == with_new);
            came |= now == with_new && torn == 0;
            points += 1;
            // The next attempt gives a whole file.
            if now == old {
                card.writes = usize::MAX;
                card.create(NAME, &new).unwrap();
                assert_eq!(card.contents(), with_new);
            }
            card.undo();

            // The same write goes wrong, and then the device takes the file away again.
            card.spoiled = Some((writes, torn));
            let result = card.create(NAME, &new);
            let expected = if result.is_ok() { &with_new } else { &old };
            assert!(card.contents() == *expected, "{filled} {writes} {torn}");
            card.undo();
            assert_eq!(card.contents(), old);
        }
    }
    println!("{points} writes torn");
    assert!(points >= 2000, "{points}");
}

#[test]
fn the_power_goes_at_every_write_to_fat16() {
    cut_everywhere(Card::new(FatType::Fat16, 6000), false);
}

#[test]
fn nothing_old_comes_to_light_on_fat16() {
    cut_everywhere(Card::new(FatType::Fat16, 6000), true);
}

#[test]
fn the_power_goes_at_every_write_to_fat32() {
    cut_everywhere(Card::new(FatType::Fat32, 70_000), false);
}

#[test]
fn nothing_old_comes_to_light_on_fat32() {
    cut_everywhere(Card::new(FatType::Fat32, 70_000), true);
}

#[test]
fn a_block_that_keeps_nothing() {
    for mut card in cards() {
        let old = card.contents();
        card.create("a-signed.psbt", &content(2000)).unwrap();
        // The last write is only a note for others.
        let notes = (card.bytes[17..19] == [0, 0]) as usize;
        let written = card.written[..card.written.len() - notes].to_vec();
        for dead in written {
            card.undo();
            card.dead = Some(dead);
            let result = card.create("a-signed.psbt", &content(2000));
            assert_eq!(result, Err(WriteError::Different));
            assert_eq!(card.contents(), old);
        }
    }
}

#[test]
fn a_full_card() {
    for mut card in cards() {
        // Every second cluster is in use, as after a long life.
        for i in 0..100 {
            card.put(&format!("P{i:03}"), &[1; BLOCK]);
        }
        for i in (0..100).step_by(2) {
            card.remove(&format!("P{i:03}"));
        }
        let mut count = 0;
        for size in [2000, 200, 9] {
            let name = |i| format!("big{i}");
            while card.create(&name(count), &content(size * BLOCK)).is_ok() {
                count += 1;
            }
        }
        assert!(count > 10);
        let image = card.bytes.clone();
        let mut before = card.contents();
        // There are enough clusters, but not in one piece.
        assert!(card.free().1 > 40);
        assert_eq!(card.create("b", &content(9 * BLOCK)), Err(WriteError::Full));
        assert!(card.bytes == image);
        card.create("c", &content(BLOCK)).unwrap();
        before.insert("c".into(), content(BLOCK));
        assert!(card.contents() == before);
    }
}

#[test]
fn a_full_folder() {
    // On FAT16 it has a fixed size, and 512 entries.
    let [mut card, mut other] = cards();
    let mut count = 0;
    let result = loop {
        let image = card.bytes.clone();
        if let Err(error) = card.create(&format!("{count}-signed.psbt"), &content(10)) {
            assert!(card.bytes == image);
            break error;
        }
        count += 1;
    };
    let all = card.contents().len();
    assert_eq!((result, all), (WriteError::Full, count + OLD.len()));
    assert!(count >= 160, "{count}");
    // On FAT32 it grows, by 16 entries at a time on this card.
    let name = |i| format!("{i}-signed.psbt");
    for i in 0..150 {
        other.create(&name(i), &content(i)).unwrap();
    }
    let contents = other.contents();
    assert_eq!(contents.len(), 150 + OLD.len());
    assert!((0..150).all(|i| contents[&name(i)] == content(i)));
    assert_eq!(other.ours(), contents);
    let (noted, counted) = other.free();
    assert_eq!(noted, counted);
}

/// A card that was pulled out too early: its table calls a cluster free that something still uses.
#[test]
fn free_clusters_that_are_in_use() {
    for mut card in cards() {
        let fat32 = card.bytes[17..19] == [0, 0];
        let half = |at: usize| u16::from_le_bytes([card.bytes[at], card.bytes[at + 1]]) as usize;
        let table = half(14) * BLOCK;
        let width = if fat32 { 4 } else { 2 };
        // The folder of FAT32 has the first cluster, and goes on in one behind the files.
        for i in 0..if fat32 { 9 } else { 0 } {
            card.put(&format!("F{i}"), b"");
        }
        let old = card.ours();
        let clean = card.bytes.clone();
        let used = (2..40).filter(|i| clean[table + i * width..][..width] != [0, 0, 0, 0][..width]);
        let used: Vec<_> = used.collect();
        assert!(used.len() > 10);
        for cluster in used {
            card.bytes = clean.clone();
            card.bytes[table + cluster * width..][..width].fill(0);
            // Some lose the rest of their chain by that. What is left must stay.
            let before = card.readable();
            card.create("new.psbt", &content(100)).unwrap();
            let mut after = card.readable();
            assert!(after.pop() == Some(content(100)));
            assert!(after == before, "{cluster}");
        }
        card.bytes = clean;
        card.create("new.psbt", &content(100)).unwrap();
        assert_eq!(card.ours().len(), old.len() + 1);
    }
}

/// The folder's chain goes on where something else is, although the folder ends before that. No reader sees it.
#[test]
fn a_folder_that_goes_on_in_something_else() {
    let [_, mut card] = cards();
    let table = card.bytes[14] as usize * BLOCK;
    let next = |card: &mut Card, cluster: usize| {
        u32::from_le_bytes(card.bytes[table + cluster * 4..][..4].try_into().unwrap()) as usize
    };
    // Fifteen of the sixteen entries of the first cluster, and the end of the folder.
    for i in 0..3 {
        card.put(&format!("F{i}"), b"");
    }
    let large = card.contents()["a much longer name than eight letters.psbt"].clone();
    let at = card.bytes.windows(100).position(|w| w == &large[..100]);
    // The files begin behind the folder.
    let data = card
        .bytes
        .windows(11)
        .position(|w| w == b"NOTES   TXT")
        .unwrap()
        / BLOCK;
    let file = at.unwrap() / BLOCK - data + 2;
    let (old, clean) = (card.ours(), card.bytes.clone());
    assert!(next(&mut card, 2) >= 0x0fff_fff8 && next(&mut card, file) == file + 1);
    // Itself, the first cluster of a file, and one in its middle.
    for other in [2, file, file + 3] {
        card.bytes = clean.clone();
        card.bytes[table + 8..][..4].copy_from_slice(&(other as u32).to_le_bytes());
        assert_eq!(card.ours(), old);
        let result = card.create("a new name for it.psbt", &content(100));
        assert_eq!(result, Err(WriteError::Unsupported), "{other}");
        assert_eq!(card.ours(), old, "{other}");
    }
    // With a cluster of its own behind the first one it goes on there.
    card.bytes = clean;
    card.create("a new name for it.psbt", &content(100))
        .unwrap();
    assert_eq!(card.ours().len(), old.len() + 1);
}

#[test]
fn cards_that_are_not_for_writing() {
    let mut small = Card::new(FatType::Fat12, 2000);
    assert_eq!(small.create("a", b"a"), Err(WriteError::Unsupported));
    let mut other = Card::new(FatType::Fat32, 70_000);
    // Only one of the tables is in use.
    other.bytes[40] |= 0x80;
    assert_eq!(other.create("a", b"a"), Err(WriteError::Unsupported));
    // The tables are too short for the clusters.
    let mut wrong = Card::new(FatType::Fat16, 6000);
    let size = u16::from_le_bytes([wrong.bytes[22], wrong.bytes[23]]);
    wrong.bytes[22..24].copy_from_slice(&(size - 1).to_le_bytes());
    let result = wrong.create("a", b"a");
    assert_eq!(result, Err(WriteError::Card(CardError::Format)));
    // The first table is where the first block of the volume is, and would be written over it.
    let mut over = Card::new(FatType::Fat16, 6000);
    over.bytes[14..16].fill(0);
    let result = over.create("a", b"a");
    assert_eq!(result, Err(WriteError::Card(CardError::Format)));
    assert!([small, other, wrong, over]
        .iter()
        .all(|c| c.written.is_empty()));
}

/// A part of a card that ends just before the last block with a number.
#[test]
fn notes_beyond_the_last_number() {
    struct Far([Block; 2]);
    impl Blocks for Far {
        fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
            *bytes = self.0[(number > 0) as usize];
            Ok(())
        }
    }
    const CLUSTERS: u32 = 65_525;
    let start = u32::MAX - CLUSTERS - 1;
    let [mut parts, mut first] = [[0; BLOCK]; 2];
    parts[450] = 0x0c;
    parts[454..458].copy_from_slice(&start.to_le_bytes());
    // Blocks of 512 bytes, one in a cluster, and a table without a size. The notes are at the end.
    first[12] = 2;
    first[13] = 1;
    first[14] = 1;
    first[16] = 1;
    first[32..36].copy_from_slice(&(CLUSTERS + 1).to_le_bytes());
    first[48..50].copy_from_slice(&[0xff; 2]);
    for block in [&mut parts, &mut first] {
        block[510..].copy_from_slice(&[0x55, 0xaa]);
    }
    assert!(Volume::open(&mut Far([parts, first])).is_ok());
}

/// A card with almost nothing on it, of any size.
struct Large {
    blocks: BTreeMap<u32, Block>,
    reads: usize,
}

impl Blocks for Large {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        self.reads += 1;
        *bytes = self.blocks.get(&number).copied().unwrap_or([0; BLOCK]);
        Ok(())
    }
}

impl Store for Large {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError> {
        self.blocks.insert(number, *bytes);
        Ok(())
    }
}

/// The devices let the watchdog bite after 400,000 blocks without a sign of the user.
#[test]
fn large_cards() {
    let clusters_of_32_kb = |gigabytes: u32| gigabytes << 15;
    for (gigabytes, expected) in [(256, Ok(())), (2000, Err(WriteError::TableTooLarge))] {
        let clusters = clusters_of_32_kb(gigabytes);
        let table = clusters / 128 + 1;
        let mut boot = [0; BLOCK];
        boot[..3].copy_from_slice(&[0xeb, 0x58, 0x90]);
        // 512 bytes in a block, 64 blocks in a cluster, 32 blocks before two tables.
        boot[11..17].copy_from_slice(&[0, 2, 64, 32, 0, 2]);
        boot[32..36].copy_from_slice(&(32 + 2 * table + 64 * clusters).to_le_bytes());
        boot[36..40].copy_from_slice(&table.to_le_bytes());
        boot[44] = 2;
        boot[510..].copy_from_slice(&[0x55, 0xaa]);
        let used = [0xff; BLOCK];
        let mut start = [0; BLOCK];
        start[..12].copy_from_slice(&used[..12]);
        let blocks = [(0, boot), (32, start), (32 + table, start)].into();
        let mut card = Large { blocks, reads: 0 };
        let volume = Volume::open(&mut card).unwrap();
        let result = volume.create(&mut card, b"new.psbt", &content(300_000));
        assert_eq!(result, expected, "{gigabytes} GB");
        assert!(card.reads < 400_000, "{} blocks were read", card.reads);
    }
}
