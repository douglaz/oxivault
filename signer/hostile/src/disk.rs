//! A memory card in the memory: one of a few formatted ones, with changes on top, that can go wrong or
//! become another one at any access.

use crate::input::Input;
use fatfs::{FatType, FileSystem, FormatVolumeOptions, FsOptions};
use oxivault_signer_files::{Block, Blocks, CardError, Store, BLOCK};
use std::collections::BTreeMap;
use std::io::{Cursor, Error, ErrorKind, Read, Result as IoResult, Seek, SeekFrom, Write};
use std::sync::LazyLock;

/// A formatted card with a few files.
pub struct Formatted {
    bytes: Vec<u8>,
    /// Where the volume begins, and its first table, its topmost folder and its data.
    pub start: u32,
    pub table: u32,
    pub table_size: u32,
    pub folder: u32,
    pub data: u32,
    pub kind: FatType,
}

pub const LONG: &str = "a much longer name than eight letters.psbt";

fn half(bytes: &[u8], at: usize) -> u32 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]]) as u32
}

fn format(kind: FatType, blocks: usize, per_cluster: u32, start: u32) -> Formatted {
    let mut volume = vec![0; blocks * BLOCK];
    let options = FormatVolumeOptions::new()
        .fat_type(kind)
        .bytes_per_cluster(per_cluster * BLOCK as u32);
    fatfs::format_volume(Cursor::new(&mut volume), options).unwrap();
    {
        let disk = FileSystem::new(Cursor::new(&mut volume), FsOptions::new()).unwrap();
        let root = disk.root_dir();
        let put = |name: &str, length: usize| {
            let content: Vec<u8> = (0..length).map(|i| (i * i / 7 + length) as u8).collect();
            let mut file = root.create_file(name).unwrap();
            file.write_all(&content).unwrap();
        };
        put("notes.txt", 9);
        put("GONE.PSB", 700);
        put(LONG, 5000);
        put("empty.psbt", 0);
        put("PAY.PSB", 1500);
        root.create_dir("Folder").unwrap();
        put("last.dfu", 513);
        root.remove("GONE.PSB").unwrap();
    }
    let word = |at| half(&volume, at) | half(&volume, at + 2) << 16;
    let table = start + half(&volume, 14);
    let table_size = match half(&volume, 22) {
        0 => word(36),
        small => small,
    };
    let folder = table + table_size * volume[16] as u32;
    let data = folder + half(&volume, 17).div_ceil(16);
    let mut bytes = vec![0; start as usize * BLOCK];
    if start > 0 {
        bytes[450] = 0x0c;
        bytes[454..458].copy_from_slice(&start.to_le_bytes());
        bytes[458..462].copy_from_slice(&(blocks as u32).to_le_bytes());
        bytes[510..512].copy_from_slice(&[0x55, 0xaa]);
    }
    bytes.extend(volume);
    Formatted {
        bytes,
        start,
        table,
        table_size,
        folder,
        data,
        kind,
    }
}

pub static FORMATTED: LazyLock<Vec<Formatted>> = LazyLock::new(|| {
    vec![
        format(FatType::Fat16, 6000, 1, 0),
        format(FatType::Fat16, 17_000, 4, 8),
        format(FatType::Fat12, 2000, 1, 0),
        format(FatType::Fat32, 70_000, 1, 0),
        format(FatType::Fat32, 68_000, 1, 63),
    ]
});

#[derive(Clone)]
pub struct Disk {
    pub base: &'static Formatted,
    over: BTreeMap<u32, Block>,
    /// How many blocks were read or written since the last look.
    pub accesses: usize,
    /// Which blocks were written, in their order.
    pub written: Vec<u32>,
    /// At this access the card becomes this one.
    pub swap: Option<(usize, Box<Disk>)>,
    /// Every access from this one on fails, up to that one.
    pub fails: std::ops::Range<usize>,
    pub error: CardError,
    /// Of the write with this number only so many bytes come to the card, and then nothing more, if the
    /// power goes, or else the card works on.
    pub torn: Option<(usize, usize, bool)>,
    off: bool,
    /// Where the other library is.
    position: u64,
}

impl Disk {
    pub fn new(base: &'static Formatted) -> Self {
        Disk {
            base,
            over: BTreeMap::new(),
            accesses: 0,
            written: vec![],
            swap: None,
            fails: usize::MAX..usize::MAX,
            error: CardError::Broken,
            torn: None,
            off: false,
            position: 0,
        }
    }

    /// The same content on a card that works.
    pub fn calm(&self) -> Self {
        Disk {
            over: self.over.clone(),
            ..Disk::new(self.base)
        }
    }

    pub fn blocks(&self) -> u32 {
        (self.base.bytes.len() / BLOCK) as u32
    }

    pub fn get(&self, number: u32) -> Option<Block> {
        if let Some(block) = self.over.get(&number) {
            return Some(*block);
        }
        self.base.bytes.as_chunks().0.get(number as usize).copied()
    }

    pub fn set(&mut self, number: u32, block: &Block) {
        if number < self.blocks() {
            self.over.insert(number, *block);
        }
    }

    pub fn poke(&mut self, number: u32, at: usize, bytes: &[u8]) {
        if let Some(mut block) = self.get(number) {
            let end = (at + bytes.len()).min(BLOCK);
            block[at..end].copy_from_slice(&bytes[..end - at]);
            self.set(number, &block);
        }
    }

    /// The card as another library sees it, which must not be given a damaged one.
    pub fn library(&mut self) -> FileSystem<&mut Disk> {
        self.position = 0;
        FileSystem::new(self, FsOptions::new()).unwrap()
    }

    fn access(&mut self) -> Result<(), CardError> {
        self.accesses += 1;
        if self.off {
            return Err(CardError::Broken);
        }
        if self.fails.contains(&self.accesses) {
            return Err(self.error);
        }
        if self
            .swap
            .as_ref()
            .is_some_and(|(at, _)| *at == self.accesses)
        {
            let (_, other) = self.swap.take().unwrap();
            (self.base, self.over) = (other.base, other.over);
        }
        Ok(())
    }

    /// Changes something, mostly where the format says how to read the rest.
    pub fn damage(&mut self, input: &mut Input) {
        let base = self.base;
        let near = |input: &mut Input| match input.below(8) {
            0 => 0,
            1 => 1,
            2 => 0x0fff_ffff,
            3 => 0x0fff_fff7,
            4 => input.word(),
            5 => u32::MAX,
            _ => input.byte() as u32,
        };
        match input.below(9) {
            0 => {
                const FIELDS: [(usize, usize); 14] = [
                    (11, 2),
                    (13, 1),
                    (14, 2),
                    (16, 1),
                    (17, 2),
                    (19, 2),
                    (22, 2),
                    (32, 4),
                    (36, 4),
                    (40, 2),
                    (44, 4),
                    (48, 2),
                    (510, 2),
                    (0, 3),
                ];
                let (at, length) = FIELDS[input.below(FIELDS.len())];
                let value = near(input).to_le_bytes();
                self.poke(base.start, at, &value[..length]);
            }
            1 | 2 => {
                let table = base.table + input.below(2) as u32 * base.table_size;
                let cluster = input.byte() as usize;
                let value = near(input);
                match base.kind {
                    FatType::Fat32 => self.poke(
                        table + cluster as u32 / 128,
                        cluster % 128 * 4,
                        &value.to_le_bytes(),
                    ),
                    FatType::Fat16 => {
                        let value = (value as u16).to_le_bytes();
                        self.poke(table, cluster * 2, &value);
                    }
                    FatType::Fat12 => {
                        let value = (value as u16).to_le_bytes();
                        self.poke(table, cluster * 3 / 2, &value);
                    }
                }
            }
            3 | 4 => {
                // Something in an entry of the folder.
                const PLACES: [usize; 12] = [0, 1, 8, 11, 13, 14, 20, 26, 28, 29, 30, 31];
                let entry = input.byte() as u32;
                let at = PLACES[input.below(PLACES.len())];
                let count = 1 + input.below(8);
                let bytes = input.bytes(count);
                self.poke(
                    base.folder + entry / 16,
                    entry as usize % 16 * 32 + at,
                    bytes,
                );
            }
            5 => {
                // An entry once more somewhere else.
                let (from, to) = (input.byte() as u32, input.byte() as u32);
                if let Some(block) = self.get(base.folder + from / 16) {
                    let entry = &block[from as usize % 16 * 32..][..32];
                    self.poke(base.folder + to / 16, to as usize % 16 * 32, entry);
                }
            }
            6 => {
                let (number, at) = (input.half() as u32, input.below(BLOCK));
                let count = input.below(40);
                self.poke(number, at, input.bytes(count));
            }
            7 => {
                let number = base.folder + input.byte() as u32;
                self.set(number, &[input.byte(); BLOCK]);
            }
            _ => {
                let (from, to) = (input.half() as u32, input.half() as u32);
                if let Some(block) = self.get(from) {
                    self.set(to, &block);
                }
            }
        }
    }
}

impl Blocks for Disk {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        self.access()?;
        *bytes = self.get(number).ok_or(CardError::Broken)?;
        Ok(())
    }
}

impl Store for Disk {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError> {
        self.access()?;
        let mut block = self.get(number).ok_or(CardError::Broken)?;
        let kept = match self.torn {
            Some((write, kept, off)) if write == self.written.len() => {
                self.off = off;
                kept
            }
            _ => BLOCK,
        };
        block[..kept].copy_from_slice(&bytes[..kept]);
        self.written.push(number);
        self.set(number, &block);
        if self.off {
            return Err(CardError::Missing);
        }
        Ok(())
    }
}

// For the other library.

impl Seek for Disk {
    fn seek(&mut self, to: SeekFrom) -> IoResult<u64> {
        let place = match to {
            SeekFrom::Start(place) => Some(place),
            SeekFrom::Current(by) => self.position.checked_add_signed(by),
            SeekFrom::End(by) => {
                let blocks = self.blocks() - self.base.start;
                (blocks as u64 * BLOCK as u64).checked_add_signed(by)
            }
        };
        self.position = place.ok_or(Error::from(ErrorKind::InvalidInput))?;
        Ok(self.position)
    }
}

impl Disk {
    /// The block where the other library is. It knows nothing of what is before the volume.
    fn here(&self) -> u32 {
        self.base.start + (self.position / BLOCK as u64) as u32
    }
}

impl Read for Disk {
    fn read(&mut self, bytes: &mut [u8]) -> IoResult<usize> {
        let at = self.position as usize % BLOCK;
        let Some(block) = self.get(self.here()) else {
            return Ok(0);
        };
        let count = bytes.len().min(BLOCK - at);
        bytes[..count].copy_from_slice(&block[at..at + count]);
        self.position += count as u64;
        Ok(count)
    }
}

impl Write for Disk {
    fn write(&mut self, bytes: &[u8]) -> IoResult<usize> {
        let at = self.position as usize % BLOCK;
        let count = bytes.len().min(BLOCK - at);
        self.poke(self.here(), at, &bytes[..count]);
        self.position += count as u64;
        Ok(count)
    }
    fn flush(&mut self) -> IoResult<()> {
        Ok(())
    }
}
