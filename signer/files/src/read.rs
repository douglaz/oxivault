//! Finding and reading files.

use crate::{half, word, Block, Blocks, CardError, BLOCK, ENTRIES, ENTRY};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Fat12,
    Fat16,
    Fat32,
}

/// Where the parts of a card are. All places are numbers of blocks.
pub struct Volume {
    pub(crate) kind: Kind,
    /// The first of the tables that join clusters to files, how many there are, and the size of each.
    pub(crate) table: u32,
    pub(crate) tables: u32,
    pub(crate) table_size: u32,
    pub(crate) data: u32,
    pub(crate) per_cluster: u32,
    pub(crate) clusters: u32,
    /// The topmost folder of FAT12 and FAT16: its place and its size.
    fixed: (u32, u32),
    /// The first cluster of the topmost folder of FAT32.
    pub(crate) root: u32,
    /// Where FAT32 notes how many clusters are free.
    pub(crate) notes: Option<u32>,
    /// All tables say the same.
    pub(crate) mirrored: bool,
}

/// Where the content of a file is.
#[derive(Clone, Copy)]
pub struct File {
    pub size: u32,
    pub(crate) first: u32,
}

/// An entry of the folder that is a file.
pub struct Entry<'a> {
    long: &'a LongName,
    pub(crate) raw: &'a [u8; ENTRY],
    /// Its number in the folder. As long as nobody writes to the card, this is always the same file.
    pub place: u32,
}

impl Entry<'_> {
    pub fn file(&self) -> File {
        File {
            size: word(self.raw, 28),
            first: half(self.raw, 20) << 16 | half(self.raw, 26),
        }
    }

    /// The letters of its name: the long one if there is one, or else the short one. What is not
    /// printable ASCII is a question mark.
    pub fn name(&self) -> impl Iterator<Item = u8> + Clone + '_ {
        let long = self.long.belongs_to(self.raw);
        let long = long.then(|| self.long.letters.iter().take_while(|&&l| l != 0).copied());
        let short = long.is_none().then(|| self.short_name());
        long.into_iter()
            .flatten()
            .chain(short.into_iter().flatten())
    }

    /// The name of 8 and 3 letters that every entry has.
    pub(crate) fn short_name(&self) -> impl Iterator<Item = u8> + Clone + '_ {
        let letters = |part: &'static core::ops::Range<usize>| {
            self.raw[part.clone()]
                .iter()
                .filter(|&&l| l != b' ')
                .map(|&l| match l {
                    0x21..=0x7e => l,
                    _ => b'?',
                })
        };
        letters(&(0..8)).chain(*b".").chain(letters(&(8..11)))
    }
}

/// Reads a chain of clusters, or a fixed folder, block after block.
pub struct Reader {
    /// The cluster, or none if all blocks are in one piece.
    cluster: Option<u32>,
    /// The next block of this cluster or piece, and how many are left in it.
    pub(crate) next: u32,
    pub(crate) left: u32,
    /// How many clusters may still follow, so that a chain without an end has one.
    more: u32,
}

impl Volume {
    /// Finds the files' part of the card: the whole of it, or its first part of a known kind.
    pub fn open<B: Blocks>(card: &mut B) -> Result<Self, CardError> {
        let mut block = [0; BLOCK];
        card.block(0, &mut block)?;
        if half(&block, 510) != 0xaa55 {
            return Err(CardError::Format);
        }
        if let Some(volume) = Self::parse(&block, 0) {
            return Ok(volume);
        }
        for i in 0..4 {
            let part = 446 + 16 * i;
            let start = word(&block, part + 8);
            if matches!(block[part + 4], 1 | 4 | 6 | 0x0b | 0x0c | 0x0e) && start != 0 {
                card.block(start, &mut block)?;
                return Self::parse(&block, start).ok_or(CardError::Format);
            }
        }
        Err(CardError::Format)
    }

    /// The first block of such a part, at `start`.
    fn parse(block: &Block, start: u32) -> Option<Self> {
        let per_cluster = block[13] as u32;
        let tables = block[16] as u32;
        if half(block, 510) != 0xaa55
            || half(block, 11) != BLOCK as u32
            || !per_cluster.is_power_of_two()
            || !matches!(tables, 1 | 2)
            // Or the first table would begin in this very block.
            || half(block, 14) == 0
        {
            return None;
        }
        let or = |small: u32, large: u32| if small == 0 { large } else { small };
        let table_size = or(half(block, 22), word(block, 36));
        let size = or(half(block, 19), word(block, 32));
        let folder = half(block, 17).div_ceil(16);
        let table = start.checked_add(half(block, 14))?;
        let fixed = table.checked_add(table_size.checked_mul(tables)?)?;
        let data = fixed.checked_add(folder)?;
        // Every place in the volume is a number of 32 bits, so nothing below overflows.
        let end = start.checked_add(size)?;
        let clusters = end.checked_sub(data)? / per_cluster;
        let kind = match clusters {
            0 => return None,
            1..4085 => Kind::Fat12,
            4085..65_525 => Kind::Fat16,
            65_525..0x0fff_fff5 => Kind::Fat32,
            _ => return None,
        };
        // They have their place before the tables. A card that says something else has none.
        let notes = start.checked_add(half(block, 48)).filter(|&n| n < table);
        Some(Volume {
            kind,
            table,
            tables,
            table_size,
            data,
            per_cluster,
            clusters,
            fixed: (fixed, folder),
            root: word(block, 44),
            notes: notes.filter(|_| kind == Kind::Fat32),
            mirrored: kind != Kind::Fat32 || half(block, 40) >> 7 & 1 == 0,
        })
    }

    fn cluster(&self, number: u32) -> Option<Reader> {
        let index = number.checked_sub(2).filter(|&i| i < self.clusters)?;
        Some(Reader {
            cluster: Some(number),
            next: self.data + index * self.per_cluster,
            left: self.per_cluster,
            more: self.clusters,
        })
    }

    /// The blocks of a file.
    pub fn read(&self, file: &File) -> Reader {
        self.cluster(file.first).unwrap_or(Reader {
            cluster: None,
            next: 0,
            left: 0,
            more: 0,
        })
    }

    pub(crate) fn folder(&self) -> Option<Reader> {
        if self.kind == Kind::Fat32 {
            return self.cluster(self.root);
        }
        let (next, left) = self.fixed;
        Some(Reader {
            cluster: None,
            next,
            left,
            more: 0,
        })
    }

    /// The cluster after this one, or none at the end of the chain.
    pub(crate) fn after<B: Blocks>(
        &self,
        card: &mut B,
        cluster: u32,
    ) -> Result<Option<u32>, CardError> {
        // A place in the table, in half bytes.
        let width = match self.kind {
            Kind::Fat12 => 3,
            Kind::Fat16 => 4,
            Kind::Fat32 => 8,
        };
        let at = cluster as usize * width / 2;
        let mut bytes = [0; 4];
        let mut block = [0; BLOCK];
        let mut held = None;
        for (i, byte) in bytes.iter_mut().take(width.div_ceil(2)).enumerate() {
            let number = ((at + i) / BLOCK) as u32;
            if held != Some(number) {
                card.block(self.table + number, &mut block)?;
                held = Some(number);
            }
            *byte = block[(at + i) % BLOCK];
        }
        let value = u32::from_le_bytes(bytes);
        let next = match self.kind {
            Kind::Fat12 if cluster % 2 == 1 => value >> 4,
            Kind::Fat12 => value & 0xfff,
            Kind::Fat16 => value,
            Kind::Fat32 => value & 0x0fff_ffff,
        };
        Ok(Some(next).filter(|&next| (2..self.clusters + 2).contains(&next)))
    }

    /// Shows the files of the folder in its order, until `look` says that it has seen enough.
    pub fn each<B: Blocks>(
        &self,
        card: &mut B,
        mut look: impl FnMut(&Entry<'_>) -> bool,
    ) -> Result<(), CardError> {
        self.each_entry(card, |entry| entry.raw[11] & 0x10 == 0 && look(entry))
    }

    /// The same with other folders in it, but without the name of the card.
    pub(crate) fn each_entry<B: Blocks>(
        &self,
        card: &mut B,
        mut look: impl FnMut(&Entry<'_>) -> bool,
    ) -> Result<(), CardError> {
        let mut folder = self.folder().ok_or(CardError::Format)?;
        let mut block = [0; BLOCK];
        let mut long = LongName::new();
        let mut place = 0;
        while place < ENTRIES && folder.next(self, card, &mut block)? {
            for raw in block.as_chunks::<ENTRY>().0 {
                match (raw[0], raw[11]) {
                    (0, _) => return Ok(()),
                    (0xe5, _) => long = LongName::new(),
                    (_, kind) if kind & 0x3f == 0x0f => long.add(raw),
                    (_, kind) => {
                        let entry = Entry {
                            long: &long,
                            raw,
                            place,
                        };
                        if kind & 0x08 == 0 && look(&entry) {
                            return Ok(());
                        }
                        long = LongName::new();
                    }
                }
                place += 1;
            }
        }
        Ok(())
    }
}

impl Reader {
    /// The next block. Says whether there was one.
    pub fn next<B: Blocks>(
        &mut self,
        volume: &Volume,
        card: &mut B,
        block: &mut Block,
    ) -> Result<bool, CardError> {
        if self.left == 0 {
            let Some(cluster) = self.cluster.filter(|_| self.more > 0) else {
                return Ok(false);
            };
            let next = volume.after(card, cluster)?;
            let Some(reader) = next.and_then(|next| volume.cluster(next)) else {
                self.cluster = None;
                return Ok(false);
            };
            *self = Reader {
                more: self.more - 1,
                ..reader
            };
        }
        card.block(self.next, block)?;
        self.next += 1;
        self.left -= 1;
        Ok(true)
    }
}

/// A long name comes in pieces of 13 letters, the last one first, before the entry that it belongs to.
pub(crate) struct LongName {
    letters: [u8; 260],
    /// The number of the piece that came last, and the check sum of the entry.
    piece: usize,
    sum: u8,
}

impl LongName {
    const PIECES: usize = 20;

    fn new() -> Self {
        LongName {
            letters: [0; 260],
            piece: 0,
            sum: 0,
        }
    }

    fn add(&mut self, entry: &[u8]) {
        let number = (entry[0] & 0x3f) as usize;
        let first = entry[0] & 0x40 != 0;
        let follows = number + 1 == self.piece && entry[13] == self.sum;
        if number == 0 || number > Self::PIECES || !(first || follows) {
            *self = Self::new();
            return;
        }
        if first {
            *self = Self::new();
            self.sum = entry[13];
        }
        self.piece = number;
        let places = (1..11)
            .step_by(2)
            .chain((14..26).step_by(2))
            .chain([28, 30]);
        for (i, at) in places.enumerate() {
            self.letters[13 * (number - 1) + i] = match half(entry, at) {
                0 | 0xffff => 0,
                letter @ 0x20..=0x7e => letter as u8,
                _ => b'?',
            };
        }
    }

    /// Whether it is complete, and has the check sum of this entry.
    fn belongs_to(&self, entry: &[u8; ENTRY]) -> bool {
        self.piece == 1 && self.sum == check_sum(&entry[..11])
    }
}

/// Of the short name, by which a long name knows its entry.
pub(crate) fn check_sum(short: &[u8]) -> u8 {
    let add = |sum: u8, &letter: &u8| sum.rotate_right(1).wrapping_add(letter);
    short.iter().fold(0, add)
}
