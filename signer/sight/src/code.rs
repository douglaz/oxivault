//! From the modules of a code to its text. Tables and numbers are those of ISO/IEC 18004.

use crate::grid::{alignments, has_finder, Grid};
use crate::{Dots, Strange, LETTERS};

/// The largest code has so many bytes, with those that correct the others.
const BYTES: usize = 3706;

/// For each level of correction (L, M, Q, H) and each version: correcting bytes in a block, and blocks.
#[rustfmt::skip]
const CORRECTING: [[u8; 40]; 4] = [
    [7, 10, 15, 20, 26, 18, 20, 24, 30, 18, 20, 24, 26, 30, 22, 24, 28, 30, 28, 28, 28, 28, 30, 30, 26, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
    [10, 16, 26, 18, 24, 16, 18, 22, 22, 26, 30, 22, 22, 24, 24, 28, 28, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28],
    [13, 22, 18, 26, 18, 24, 18, 22, 20, 24, 28, 26, 24, 20, 30, 24, 28, 28, 26, 30, 28, 30, 30, 30, 30, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
    [17, 28, 22, 16, 22, 28, 26, 26, 24, 28, 24, 28, 22, 24, 24, 30, 28, 28, 26, 28, 30, 24, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
];
#[rustfmt::skip]
const BLOCKS: [[u8; 40]; 4] = [
    [1, 1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 6, 6, 6, 6, 7, 8, 8, 9, 9, 10, 12, 12, 12, 13, 14, 15, 16, 17, 18, 19, 19, 20, 21, 22, 24, 25],
    [1, 1, 1, 2, 2, 4, 4, 4, 5, 5, 5, 8, 9, 9, 10, 10, 11, 13, 14, 16, 17, 17, 18, 20, 21, 23, 25, 26, 28, 29, 31, 33, 35, 37, 38, 40, 43, 45, 47, 49],
    [1, 1, 2, 2, 4, 4, 6, 6, 8, 8, 8, 10, 12, 16, 12, 17, 16, 18, 21, 20, 23, 23, 25, 27, 29, 34, 34, 35, 38, 40, 43, 45, 48, 51, 53, 56, 59, 62, 65, 68],
    [1, 1, 2, 4, 4, 4, 5, 6, 8, 8, 11, 11, 16, 16, 18, 16, 19, 21, 25, 25, 25, 34, 30, 32, 35, 37, 40, 42, 45, 48, 51, 54, 57, 60, 63, 66, 70, 74, 77, 81],
];

/// The powers of 2 in the field of 256 numbers, twice, and the logarithms.
const POWERS: [u8; 510] = {
    let (mut powers, mut i, mut x) = ([0; 510], 0, 1);
    while i < 510 {
        powers[i] = x as u8;
        x = if x & 128 == 0 {
            x << 1
        } else {
            (x << 1) ^ 0x11d
        };
        i += 1;
    }
    powers
};
const LOGS: [u8; 256] = {
    let (mut logs, mut i) = ([0; 256], 0);
    while i < 255 {
        logs[POWERS[i] as usize] = i as u8;
        i += 1;
    }
    logs
};

fn times(a: u8, b: u8) -> u8 {
    if a == 0 || b == 0 {
        return 0;
    }
    POWERS[usize::from(LOGS[usize::from(a)]) + usize::from(LOGS[usize::from(b)])]
}

pub(crate) struct Memory {
    /// As they are in the code, and then without what corrects them.
    bytes: [u8; BYTES],
    data: [u8; BYTES],
    text: [u8; LETTERS],
}

impl Memory {
    pub(crate) const fn new() -> Self {
        Memory {
            bytes: [0; BYTES],
            data: [0; BYTES],
            text: [0; LETTERS],
        }
    }

    pub(crate) fn wipe(&mut self) {
        self.bytes.fill(0);
        self.data.fill(0);
        self.text.fill(0);
    }

    pub(crate) fn text(&self, length: usize) -> &[u8] {
        &self.text[..length]
    }

    /// The length of the text. Nothing if this is no code, or too much of it is wrong.
    pub(crate) fn read(&mut self, dots: &Dots, grid: &Grid) -> Option<Result<usize, Strange>> {
        let (level, mask) = format(dots, grid)?;
        let count = self.collect(dots, grid, mask);
        let length = self.correct(level, grid.version(), count)?;
        let mut bits = Bits {
            bytes: &self.data[..length],
            at: 0,
        };
        Some(letters(&mut bits, grid.version(), &mut self.text).ok_or(Strange))
    }

    /// All bytes of the code, in its order: in pairs of columns from the right, up and down.
    fn collect(&mut self, dots: &Dots, grid: &Grid, mask: u32) -> usize {
        let size = grid.size();
        let (places, many) = alignments(grid.version());
        let places = &places[..many];
        let (mut bits, mut byte) = (0, 0u8);
        // Column 6 is a line of stripes, and no pair has it.
        for pair in 0..(size - 1) / 2 {
            let right = size - 1 - 2 * pair;
            let right = if right > 6 { right } else { right - 1 };
            for i in 0..size {
                let y = if pair % 2 == 0 { size - 1 - i } else { i };
                for x in [right, right - 1] {
                    if fixed(x, y, size, places) {
                        continue;
                    }
                    byte = byte << 1 | u8::from(grid.dark(dots, x, y) != masked(mask, x, y));
                    bits += 1;
                    if bits % 8 == 0 {
                        self.bytes[bits / 8 - 1] = byte;
                    }
                }
            }
        }
        bits / 8
    }

    /// Corrects each block, and puts its data behind that of the one before. Gives the length of all data.
    fn correct(&mut self, level: usize, version: usize, count: usize) -> Option<usize> {
        let correcting = usize::from(CORRECTING[level][version - 1]);
        let blocks = usize::from(BLOCKS[level][version - 1]);
        // The last blocks have one byte of data more than the first.
        let (short, longer) = (count / blocks - correcting, count % blocks);
        let data = count - blocks * correcting;
        // Bytes of the smallest codes that are only there to notice that too many are wrong.
        let spare = match (version, level) {
            (1, 0) => 3,
            (1, 1) | (2, 0) => 2,
            _ => 0,
        };
        let mut length = 0;
        for block in 0..blocks {
            let own = short + usize::from(block >= blocks - longer);
            let mut bytes = [0; 255];
            let bytes = &mut bytes[..own + correcting];
            for (i, byte) in bytes.iter_mut().enumerate() {
                *byte = self.bytes[if i >= own {
                    data + (i - own) * blocks + block
                } else if i < short {
                    i * blocks + block
                } else {
                    short * blocks + block - (blocks - longer)
                }];
            }
            if !mend(bytes, correcting, spare) {
                return None;
            }
            self.data[length..][..own].copy_from_slice(&bytes[..own]);
            length += own;
        }
        Some(length)
    }
}

/// The level of correction, and the mask. Both are there twice, and a few of their bits may be wrong.
fn format(dots: &Dots, grid: &Grid) -> Option<(usize, u32)> {
    let size = grid.size();
    let bits = |places: [(usize, usize); 15]| {
        places.iter().fold(0u32, |bits, &(x, y)| {
            bits << 1 | u32::from(grid.dark(dots, x, y))
        })
    };
    let skip = |i: usize| i + usize::from(i >= 6);
    // From the highest bit: below the top left finder to the right, and then up.
    let first = bits(core::array::from_fn(|i| {
        if i < 8 {
            (skip(i), 8)
        } else {
            (8, skip(14 - i))
        }
    }));
    let second = bits(core::array::from_fn(|i| {
        if i < 7 {
            (8, size - 1 - i)
        } else {
            (size + i - 15, 8)
        }
    }));
    let (wrong, format) = (0..32u32)
        .map(|format| {
            let mut rest = format << 10;
            for i in (10..15).rev() {
                if rest >> i & 1 != 0 {
                    rest ^= 0x537 << (i - 10);
                }
            }
            let right = (format << 10 | rest) ^ 0x5412;
            (
                (first ^ right)
                    .count_ones()
                    .min((second ^ right).count_ones()),
                format,
            )
        })
        .min()?;
    (wrong <= 3).then_some(([1, 0, 3, 2][(format >> 3) as usize], format & 7))
}

/// Whether the module is the same in each code of its size, or says what kind of code it is.
fn fixed(x: usize, y: usize, size: usize, places: &[usize]) -> bool {
    let corner = x < 9 && y < 9 || x < 9 && y >= size - 8 || x >= size - 8 && y < 9;
    let version = size >= 45 && (x < 6 && y >= size - 11 || y < 6 && x >= size - 11);
    let near = |place: usize| {
        places
            .iter()
            .copied()
            .find(|&middle| middle.abs_diff(place) <= 2)
    };
    let alignment =
        || matches!((near(x), near(y)), (Some(x), Some(y)) if !has_finder(places, x, y));
    corner || version || x == 6 || y == 6 || alignment()
}

fn masked(mask: u32, x: usize, y: usize) -> bool {
    let sum = match mask {
        0 => (x + y) % 2,
        1 => y % 2,
        2 => x % 3,
        3 => (x + y) % 3,
        4 => (x / 3 + y / 2) % 2,
        5 => x * y % 2 + x * y % 3,
        6 => (x * y % 2 + x * y % 3) % 2,
        _ => ((x + y) % 2 + x * y % 3) % 2,
    };
    sum == 0
}

/// Corrects a block of a Reed-Solomon code whose last bytes are for that. False if too many are wrong.
fn mend(bytes: &mut [u8], correcting: usize, spare: usize) -> bool {
    /// More than all correcting bytes of a block.
    const MOST: usize = 31;
    let sums = |bytes: &[u8]| -> [u8; MOST] {
        core::array::from_fn(|i| {
            let all = bytes
                .iter()
                .fold(0, |sum, &byte| times(sum, POWERS[i]) ^ byte);
            if i < correcting {
                all
            } else {
                0
            }
        })
    };
    let syndromes = sums(bytes);
    if syndromes == [0; MOST] {
        return true;
    }
    // Berlekamp and Massey: the shortest polynomial that has the wrong places as its roots.
    let (mut places, mut before) = ([0; MOST], [0; MOST]);
    (places[0], before[0]) = (1, 1);
    let (mut wrong, mut gap, mut last) = (0, 1, 1);
    for n in 0..correcting {
        let off = (0..=wrong.min(n)).fold(0, |sum, i| sum ^ times(places[i], syndromes[n - i]));
        if off == 0 {
            gap += 1;
            continue;
        }
        let kept = places;
        let factor = divided(off, last);
        for i in gap..MOST {
            places[i] ^= times(factor, before[i - gap]);
        }
        if 2 * wrong <= n {
            (wrong, before, last, gap) = (n + 1 - wrong, kept, off, 1);
        } else {
            gap += 1;
        }
    }
    if 2 * wrong + spare > correcting {
        return false;
    }
    // Forney: how wrong each of them is.
    let amounts: [u8; MOST] = core::array::from_fn(|n| {
        let sum = (0..=n).fold(0, |sum, i| sum ^ times(places[i], syndromes[n - i]));
        if n < correcting {
            sum
        } else {
            0
        }
    });
    let length = bytes.len();
    for (i, byte) in bytes.iter_mut().enumerate() {
        let power = length - 1 - i;
        let root = POWERS[255 - power];
        let value = |numbers: &[u8]| {
            numbers
                .iter()
                .rev()
                .fold(0, |sum, &number| times(sum, root) ^ number)
        };
        if value(&places) == 0 {
            let mut odd = places;
            odd.iter_mut().step_by(2).for_each(|number| *number = 0);
            let slope = value(&odd);
            if slope == 0 {
                return false;
            }
            // The odd part has one power of the root more than the derivative, which makes up for its factor.
            *byte ^= divided(value(&amounts), slope);
        }
    }
    sums(bytes) == [0; MOST]
}

/// `b` is not 0.
fn divided(a: u8, b: u8) -> u8 {
    if a == 0 {
        return 0;
    }
    POWERS[255 + usize::from(LOGS[usize::from(a)]) - usize::from(LOGS[usize::from(b)])]
}

struct Bits<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Bits<'_> {
    fn take(&mut self, count: usize) -> Option<usize> {
        if self.at + count > self.bytes.len() * 8 {
            return None;
        }
        let bits = self.at..self.at + count;
        self.at = bits.end;
        Some(bits.fold(0, |sum, i| {
            sum << 1 | usize::from(self.bytes[i / 8] >> (7 - i % 8) & 1)
        }))
    }
}

/// The text in the data, and its length. Nothing if there is anything but digits, letters and bytes.
fn letters(bits: &mut Bits, version: usize, text: &mut [u8; LETTERS]) -> Option<usize> {
    let class = match version {
        1..=9 => 0,
        10..=26 => 1,
        _ => 2,
    };
    let mut length = 0;
    let mut put = |byte: u8| {
        *text.get_mut(length)? = byte;
        length += 1;
        Some(())
    };
    // A code with no space for the mark of its end has none.
    loop {
        match bits.take(4).unwrap_or(0) {
            0 => return (length != 0).then_some(length),
            1 => {
                let mut count = bits.take([10, 12, 14][class])?;
                while count > 0 {
                    let some = count.min(3);
                    let mut number = bits.take([4, 7, 10][some - 1])?;
                    for unit in [100, 10, 1].into_iter().skip(3 - some) {
                        put(b'0'
                            + u8::try_from(number / unit)
                                .ok()
                                .filter(|&digit| digit < 10)?)?;
                        number %= unit;
                    }
                    count -= some;
                }
            }
            2 => {
                const LETTER: &[u8; 45] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:";
                let mut count = bits.take([9, 11, 13][class])?;
                while count > 1 {
                    let pair = bits.take(11)?;
                    put(*LETTER.get(pair / 45)?)?;
                    put(LETTER[pair % 45])?;
                    count -= 2;
                }
                if count == 1 {
                    put(*LETTER.get(bits.take(6)?)?)?;
                }
            }
            4 => {
                for _ in 0..bits.take([8, 16, 16][class])? {
                    put(bits.take(8)? as u8)?;
                }
            }
            _ => return None,
        }
    }
}
