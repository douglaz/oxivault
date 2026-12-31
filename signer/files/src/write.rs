//! Adding a new file, so that the power may go at any moment.
//!
//! The order of the writes is what counts. First the content goes to clusters that no file has, then the
//! tables join these clusters, and all of it is read back. Until then no reader sees a difference. The
//! file appears with a single block at the end: the one in the folder that has its short entry, or that
//! opens the way to it. Nothing here writes to a block with the content of another file, also
//! if a damaged table calls it free.

use crate::read::{check_sum, Kind};
use crate::{word, Block, Blocks, CardError, File, Volume, BLOCK, ENTRIES, ENTRY};
use core::ops::Range;

/// A card that can be written to.
pub trait Store: Blocks {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteError {
    Card(CardError),
    /// A file or a folder has this name, or the same in capital letters.
    Exists,
    /// There is no place in one piece for the content, or none for the name.
    Full,
    /// FAT12, conflicting table copies, or allocation that cannot be verified.
    Unsupported,
    /// Searching this FAT32 table would exceed the block read budget.
    TableTooLarge,
    /// The card has other bytes than those that were written.
    Different,
}

impl From<CardError> for WriteError {
    fn from(error: CardError) -> Self {
        WriteError::Card(error)
    }
}

/// How many entries fit into a block, how many letters of a long name into one, and how many entries a
/// name takes at most.
const PER_BLOCK: usize = BLOCK / ENTRY;
const LETTERS: usize = 13;
const MOST: usize = 6;
/// How often the table may be wrong about a free place. Each time takes two looks at all of it.
const TRIES: u32 = 8;
/// So many blocks of the table may be read to find a place. Whoever runs this has to feed a watchdog, and
/// does so only for some hundred thousand blocks: two such places and one more look at the whole table. The
/// table of a card of 256 GB has 65,536.
const MOST_READ: u32 = 132_000;
/// The longest name of a new file.
pub(crate) const LONGEST: usize = (MOST - 1) * LETTERS;

const FREE: u8 = 0xe5;
/// The first day of the calendar: this device has no clock.
const DAY: [u8; 2] = 0x0021u16.to_le_bytes();
const IS_FILE: u8 = 0x20;
const IS_LONG_NAME: u8 = 0x0f;

/// The entries of a new file.
struct Entries {
    raw: [[u8; ENTRY]; MOST],
    count: usize,
}

/// Where they go.
struct Place {
    /// The block, and the first of the entries in it.
    block: u32,
    at: usize,
    /// If they do not fit there, all of them are at the start of this block, and the first one has the way
    /// to it.
    next: Option<u32>,
    /// The folder ends in this block, and only free entries come before its end from `at` on.
    last: bool,
    /// The block after them, if it has something behind the end of the folder that must not come to light.
    behind: Option<u32>,
}

impl Volume {
    /// Adds a file with these bytes to the folder, and reads all of it back. The name must be one that FAT
    /// allows, of at most 65 printable letters.
    pub fn create<S: Store>(
        &self,
        card: &mut S,
        name: &[u8],
        bytes: &[u8],
    ) -> Result<(), WriteError> {
        if self.kind == Kind::Fat12 || !self.mirrored {
            return Err(WriteError::Unsupported);
        }
        // Or the end of a table would be in the content of a file.
        if (self.clusters + 2).div_ceil(self.per_table_block()) > self.table_size {
            return Err(CardError::Format.into());
        }
        let number = self.free_number(card, name)?;
        let per_cluster = self.per_cluster as usize * BLOCK;
        let count = bytes.len().div_ceil(per_cluster) as u32;
        // An empty file has no cluster.
        let first = if count == 0 {
            0
        } else {
            self.run(card, 2, count)?
        };
        let entries = Entries::new(name, number, first, bytes.len());
        let place = match self.place(card, entries.count)? {
            Some(place) => place,
            None => {
                self.grow(card, first + count)?;
                self.place(card, entries.count)?.ok_or(WriteError::Full)?
            }
        };
        if let Some(number) = place.next.or(place.behind) {
            self.belongs_to_folder(card, number)?;
        }

        let start = self.data + first.saturating_sub(2) * self.per_cluster;
        for (block, part) in (start..).zip(bytes.chunks(BLOCK)) {
            let mut content = [0; BLOCK];
            content[..part.len()].copy_from_slice(part);
            write(card, block, &content)?;
        }
        // The first table counts, so it comes last.
        for table in (0..self.tables).rev() {
            self.join(card, self.table + table * self.table_size, first, count)?;
        }
        let mut result = entries.write(card, &place);
        if result.is_ok() && !self.reads(card, name, bytes) {
            result = Err(WriteError::Different);
        }
        // Whether these succeed changes nothing for the answer. The note is a hint for others.
        let _ = match result {
            Ok(()) => self.note(card, count),
            Err(_) => entries.withdraw(card, &place),
        };
        result
    }

    /// Makes sure that nothing has this name, and finds a number for a short name that is free too.
    fn free_number<S: Store>(&self, card: &mut S, name: &[u8]) -> Result<u32, WriteError> {
        let mut exists = false;
        let mut highest = 0;
        self.each_entry(card, |entry| {
            exists |= alike(entry.name(), name) || alike(entry.short_name(), name);
            if let Some(digits) = entry.raw[..8].strip_prefix(START) {
                let digit = |b: &u8| b.checked_sub(b'0').filter(|d| *d < 10);
                let number = digits
                    .iter()
                    .try_fold(0, |n, b| Some(10 * n + digit(b)? as u32));
                highest = highest.max(number.unwrap_or(0));
            }
            exists
        })?;
        if exists {
            return Err(WriteError::Exists);
        }
        if highest >= MOST_NUMBERS {
            return Err(WriteError::Full);
        }
        Ok(highest + 1)
    }

    /// The first of so many clusters in one piece that no file has, from this one on.
    fn run<S: Store>(&self, card: &mut S, from: u32, count: u32) -> Result<u32, WriteError> {
        let mut from = from;
        let blocks = (self.clusters + 2).div_ceil(self.per_table_block());
        let tries = TRIES.min(MOST_READ / (2 * blocks));
        if tries == 0 {
            return Err(WriteError::TableTooLarge);
        }
        for _ in 0..tries {
            let first = self.free(card, from, count)?;
            match self.claimed(card, first..first + count)? {
                None => return Ok(first),
                Some(last) => from = last + 1,
            }
        }
        Err(WriteError::Unsupported)
    }

    /// The same, but as the table says it.
    fn free<S: Store>(&self, card: &mut S, from: u32, count: u32) -> Result<u32, WriteError> {
        let mut block = [0; BLOCK];
        let per_block = self.per_table_block();
        let mut free = 0;
        for cluster in 0..self.clusters + 2 {
            if cluster % per_block == 0 {
                card.block(self.table + cluster / per_block, &mut block)?;
            }
            let used = self.get(&block, cluster) != 0;
            // The first two are no clusters. A damaged table could call the folder itself free.
            let folder = self.kind == Kind::Fat32 && cluster == self.root;
            if cluster < from.max(2) || used || folder {
                free = 0;
                continue;
            }
            free += 1;
            if free == count {
                return Ok(cluster + 1 - count);
            }
        }
        Err(WriteError::Full)
    }

    /// The last of these clusters that something still has, although the table calls them free, as after a
    /// card was pulled out too early. Only a file in another folder that begins in one of them is not seen.
    fn claimed<S: Store>(&self, card: &mut S, run: Range<u32>) -> Result<Option<u32>, CardError> {
        let mut last = None;
        self.each_use(card, |cluster| {
            if run.contains(&cluster) {
                last = last.max(Some(cluster));
            }
        })?;
        Ok(last)
    }

    /// The folder may go on in a cluster behind its end. No reader comes there, so nobody has noticed if a
    /// damaged table leads to a file, or back to the folder's own start.
    fn belongs_to_folder<S: Store>(&self, card: &mut S, number: u32) -> Result<(), WriteError> {
        let from_data = number.wrapping_sub(self.data);
        // The folder of FAT16 is before the data, in one piece.
        if self.kind != Kind::Fat32 || !from_data.is_multiple_of(self.per_cluster) {
            return Ok(());
        }
        let cluster = from_data / self.per_cluster + 2;
        let mut uses = 0;
        self.each_use(card, |used| uses += (used == cluster) as u32)?;
        if uses > 1 || cluster == self.root {
            return Err(WriteError::Unsupported);
        }
        Ok(())
    }

    /// Every cluster that a file or folder begins with, and every one that follows another one.
    fn each_use<S: Store>(&self, card: &mut S, mut look: impl FnMut(u32)) -> Result<(), CardError> {
        self.each_entry(card, |entry| {
            let File { size, first } = entry.file();
            // A folder has no size.
            if size > 0 || entry.raw[11] & 0x10 != 0 {
                look(first);
            }
            false
        })?;
        let mut block = [0; BLOCK];
        let per_block = self.per_table_block();
        for cluster in 0..self.clusters + 2 {
            if cluster % per_block == 0 {
                card.block(self.table + cluster / per_block, &mut block)?;
            }
            look(self.get(&block, cluster));
        }
        Ok(())
    }

    fn per_table_block(&self) -> u32 {
        (BLOCK / self.width()) as u32
    }

    /// The bytes of a number in the table.
    fn width(&self) -> usize {
        match self.kind {
            Kind::Fat32 => 4,
            _ => 2,
        }
    }

    fn get(&self, block: &Block, cluster: u32) -> u32 {
        let at = (cluster % self.per_table_block()) as usize * self.width();
        match self.kind {
            Kind::Fat32 => word(block, at) & 0x0fff_ffff,
            _ => crate::half(block, at),
        }
    }

    fn put(&self, block: &mut Block, cluster: u32, next: u32) {
        let at = (cluster % self.per_table_block()) as usize * self.width();
        if self.kind == Kind::Fat32 {
            // The upper four bits belong to somebody else.
            let value = word(block, at) & 0xf000_0000 | next;
            block[at..at + 4].copy_from_slice(&value.to_le_bytes());
        } else {
            block[at..at + 2].copy_from_slice(&(next as u16).to_le_bytes());
        }
    }

    /// Gives the folder one more cluster, which is empty: whoever reads the folder sees no difference. The
    /// clusters before `from` are for the file. Only FAT32 can do that.
    fn grow<S: Store>(&self, card: &mut S, from: u32) -> Result<(), WriteError> {
        if self.kind != Kind::Fat32 {
            return Err(WriteError::Full);
        }
        let mut last = self.root;
        let mut entries = self.per_cluster * PER_BLOCK as u32;
        while let Some(next) = self.after(card, last)? {
            last = next;
            entries += self.per_cluster * PER_BLOCK as u32;
            if entries >= ENTRIES {
                return Err(WriteError::Full);
            }
        }
        let new = self.run(card, from, 1)?;
        let start = self.data + (new - 2) * self.per_cluster;
        for number in start..start + self.per_cluster {
            write(card, number, &[0; BLOCK])?;
        }
        let tables = (0..self.tables)
            .rev()
            .map(|t| self.table + t * self.table_size);
        for table in tables.clone() {
            self.join(card, table, new, 1)?;
        }
        for table in tables {
            let number = table + last / self.per_table_block();
            let mut block = [0; BLOCK];
            card.block(number, &mut block)?;
            self.put(&mut block, last, new);
            write(card, number, &block)?;
        }
        let _ = self.note(card, 1);
        Ok(())
    }

    /// Joins the clusters in one of the tables.
    fn join<S: Store>(
        &self,
        card: &mut S,
        table: u32,
        first: u32,
        count: u32,
    ) -> Result<(), WriteError> {
        let per_block = self.per_table_block();
        let mut cluster = first;
        while cluster < first + count {
            let number = table + cluster / per_block;
            let mut block = [0; BLOCK];
            card.block(number, &mut block)?;
            loop {
                let next = if cluster + 1 == first + count {
                    0x0fff_ffff
                } else {
                    cluster + 1
                };
                self.put(&mut block, cluster, next);
                cluster += 1;
                if cluster == first + count || cluster.is_multiple_of(per_block) {
                    break;
                }
            }
            write(card, number, &block)?;
        }
        Ok(())
    }

    /// Finds a place for so many entries, one behind the other. They are in one block, or over the end of
    /// the last one in use. Nothing if the folder is full.
    fn place<S: Store>(&self, card: &mut S, count: usize) -> Result<Option<Place>, WriteError> {
        let mut folder = self.folder().ok_or(CardError::Format)?;
        let mut block = [0; BLOCK];
        let mut over: Option<Place> = None;
        for _ in 0..ENTRIES / PER_BLOCK as u32 {
            if !folder.next(self, card, &mut block)? {
                break;
            }
            let number = folder.next - 1;
            if let Some(place) = over {
                return Ok(Some(Place {
                    next: Some(number),
                    ..place
                }));
            }
            let entries = block.as_chunks::<ENTRY>().0;
            let end = entries.iter().position(|e| e[0] == 0);
            let end = end.unwrap_or(PER_BLOCK);
            let mut free = 0;
            for (at, entry) in entries.iter().enumerate() {
                free = if at >= end || entry[0] == FREE {
                    free + 1
                } else {
                    0
                };
                if free < count {
                    continue;
                }
                let last = at >= end;
                let mut behind = None;
                if last && at + 1 == PER_BLOCK && folder.next(self, card, &mut block)? {
                    behind = (block[0] != 0).then_some(folder.next - 1);
                }
                return Ok(Some(Place {
                    block: number,
                    at: at + 1 - count,
                    next: None,
                    last,
                    behind,
                }));
            }
            if end < PER_BLOCK {
                over = Some(Place {
                    block: number,
                    at: PER_BLOCK - free,
                    next: None,
                    last: true,
                    behind: None,
                });
            }
        }
        Ok(None)
    }

    /// Whether the card has a file with this name and these bytes.
    fn reads<S: Store>(&self, card: &mut S, name: &[u8], bytes: &[u8]) -> bool {
        let mut found = None;
        let looked = self.each(card, |entry| {
            let same = entry.name().eq(name.iter().copied());
            if same {
                found = Some(entry.file());
            }
            same
        });
        let Some(file) = found.filter(|f| looked.is_ok() && f.size as usize == bytes.len()) else {
            return false;
        };
        let mut reader = self.read(&file);
        let mut block = [0; BLOCK];
        bytes.chunks(BLOCK).all(|part| {
            matches!(reader.next(self, card, &mut block), Ok(true)) && block[..part.len()] == *part
        })
    }

    /// FAT32 notes how many clusters are free, for others who do not want to count.
    fn note<S: Store>(&self, card: &mut S, less: u32) -> Result<(), WriteError> {
        const SIGNS: [(usize, u32); 3] = [(0, 0x4161_5252), (484, 0x6141_7272), (508, 0xaa55_0000)];
        const COUNT: usize = 488;
        let Some(number) = self.notes else {
            return Ok(());
        };
        let mut block = [0; BLOCK];
        card.block(number, &mut block)?;
        let count = word(&block, COUNT);
        if SIGNS.iter().any(|&(at, sign)| word(&block, at) != sign) || count > self.clusters {
            return Ok(());
        }
        block[COUNT..COUNT + 4].copy_from_slice(&count.saturating_sub(less).to_le_bytes());
        write(card, number, &block)
    }
}

/// How the short names of new files begin. Four digits follow.
const START: &[u8] = b"SIGN";
const MOST_NUMBERS: u32 = 9999;

impl Entries {
    fn new(name: &[u8], number: u32, first: u32, size: usize) -> Self {
        assert!(!name.is_empty() && name.len() <= LONGEST);
        let mut short = [b' '; 11];
        short[..4].copy_from_slice(START);
        for (place, letter) in short[4..8].iter_mut().rev().enumerate() {
            *letter = b'0' + (number / 10u32.pow(place as u32) % 10) as u8;
        }
        let ending = name.rsplit(|b| *b == b'.').next().unwrap_or(b"");
        for (letter, end) in short[8..].iter_mut().zip(ending) {
            *letter = end.to_ascii_uppercase();
        }
        let sum = check_sum(&short);
        let pieces = name.len().div_ceil(LETTERS);
        let mut raw = [[0; ENTRY]; MOST];
        // The last piece of the name comes first.
        for (i, piece) in name.chunks(LETTERS).enumerate() {
            let entry = &mut raw[pieces - 1 - i];
            let is_last = if i + 1 == pieces { 0x40 } else { 0 };
            entry[0] = (i + 1) as u8 | is_last;
            entry[11] = IS_LONG_NAME;
            entry[13] = sum;
            // A name that does not fill its piece ends with a zero, and ones follow.
            let places = (1..11)
                .step_by(2)
                .chain((14..26).step_by(2))
                .chain([28, 30]);
            for (j, at) in places.enumerate() {
                let letter = match piece.get(j) {
                    Some(&letter) => letter as u16,
                    None if j == piece.len() => 0,
                    None => 0xffff,
                };
                entry[at..at + 2].copy_from_slice(&letter.to_le_bytes());
            }
        }
        let entry = &mut raw[pieces];
        entry[..11].copy_from_slice(&short);
        entry[11] = IS_FILE;
        // When it was made, read and changed.
        for at in [16, 18, 24] {
            entry[at..at + 2].copy_from_slice(&DAY);
        }
        let [a, b, c, d] = first.to_le_bytes();
        entry[20..22].copy_from_slice(&[c, d]);
        entry[26..28].copy_from_slice(&[a, b]);
        entry[28..32].copy_from_slice(&(size as u32).to_le_bytes());
        Entries {
            raw,
            count: pieces + 1,
        }
    }

    /// The file is there after the last of these writes, and not before.
    fn write<S: Store>(&self, card: &mut S, place: &Place) -> Result<(), WriteError> {
        let entries = &self.raw[..self.count];
        let mut block = [0; BLOCK];
        if let Some(behind) = place.behind {
            write(card, behind, &block)?;
        }
        if let Some(next) = place.next {
            // Nobody reads this block yet, because the folder ends before it.
            for (to, entry) in block.as_chunks_mut().0.iter_mut().zip(entries) {
                *to = *entry;
            }
            write(card, next, &block)?;
        }
        card.block(place.block, &mut block)?;
        if place.last {
            // Behind the end of the folder there may be old bytes. They have to go while the end is still
            // there: a write that moves it may stop anywhere.
            let slots = block.as_chunks_mut::<ENTRY>().0;
            let end = slots.iter().position(|slot| slot[0] == 0);
            let behind = &mut slots[end.unwrap_or(PER_BLOCK)..];
            if behind.as_flattened().iter().any(|&byte| byte != 0) {
                behind.fill([0; ENTRY]);
                write(card, place.block, &block)?;
            }
        }
        let slots = &mut block.as_chunks_mut::<ENTRY>().0[place.at..];
        if place.next.is_some() {
            // The way to the next block.
            for slot in slots {
                *slot = [0; ENTRY];
                slot[0] = FREE;
            }
        } else {
            // First as free entries. Then the last write changes one byte of each, and even if it stops
            // within the block, no entry is there in part.
            for (slot, entry) in slots.iter_mut().zip(entries) {
                *slot = *entry;
                slot[0] = FREE;
            }
            write(card, place.block, &block)?;
            let slots = &mut block.as_chunks_mut::<ENTRY>().0[place.at..];
            slots[..self.count].copy_from_slice(entries);
        }
        write(card, place.block, &block)
    }

    /// Takes the file away again. Its clusters stay in use, and no other file loses anything.
    fn withdraw<S: Store>(&self, card: &mut S, place: &Place) -> Result<(), WriteError> {
        let (number, at) = match place.next {
            Some(next) => (next, 0),
            None => (place.block, place.at),
        };
        let mut block = [0; BLOCK];
        card.block(number, &mut block)?;
        for slot in block.as_chunks_mut::<ENTRY>().0[at..]
            .iter_mut()
            .take(self.count)
        {
            // The entries never came here. Without the end of the folder, old bytes would come to light.
            if slot[0] == 0 {
                break;
            }
            slot[0] = FREE;
        }
        write(card, number, &block)
    }
}

/// Whether two names are the same for a card, which does not tell capital letters from small ones.
fn alike(letters: impl Iterator<Item = u8>, name: &[u8]) -> bool {
    let small = name.iter().map(u8::to_ascii_lowercase);
    letters.map(|letter| letter.to_ascii_lowercase()).eq(small)
}

/// Writes a block, and looks whether it is there.
fn write<S: Store>(card: &mut S, number: u32, bytes: &Block) -> Result<(), WriteError> {
    card.write(number, bytes)?;
    let mut now = [0; BLOCK];
    card.block(number, &mut now)?;
    if now == *bytes {
        Ok(())
    } else {
        Err(WriteError::Different)
    }
}
