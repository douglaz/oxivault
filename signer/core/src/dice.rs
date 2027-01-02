//! Wallet words from the ordered ASCII digits of throws of a six-sided die.

// The translator models range loops and explicit comparisons.
#![allow(clippy::manual_range_contains, clippy::needless_range_loop)]

use crate::hash::sha256;
use crate::word_list::WORDS;

/// Keeps the throw buffer small and bounds the work before the next page.
pub const MAX_THROWS: usize = 256;

#[derive(Clone, Copy)]
pub enum DiceLength {
    Twelve,
    TwentyFour,
}

impl DiceLength {
    pub fn minimum(self) -> usize {
        match self {
            Self::Twelve => 50,
            Self::TwentyFour => 99,
        }
    }

    pub fn word_count(self) -> usize {
        match self {
            Self::Twelve => 12,
            Self::TwentyFour => 24,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum DiceRefusal {
    TooFew,
    TooMany,
    InvalidThrow,
    BadDice,
}

/// Counts one face across the entire list.
fn count_face(rolls: &[u8], face: u8) -> usize {
    let mut count = 0;
    for &throw in rolls {
        count += (throw == face) as usize;
    }
    count
}

/// Whether the whole list has this period, including any partial repetition at the end.
fn repeats(rolls: &[u8], period: usize) -> bool {
    let mut same = true;
    for i in period..rolls.len() {
        same &= rolls[i] == rolls[i - period];
    }
    same
}

fn bad_dice(rolls: &[u8], length: DiceLength) -> bool {
    let mut bad = false;
    for face in b'1'..b'7' {
        let count = count_face(rolls, face);
        let (count, all) = match length {
            DiceLength::Twelve => (2 * count, rolls.len()),
            DiceLength::TwentyFour => (5 * count, 2 * rolls.len()),
        };
        bad |= count >= all;
    }
    for period in 1..7 {
        bad |= repeats(rolls, period);
    }
    bad
}

fn check(rolls: &[u8], length: DiceLength) -> Result<(), DiceRefusal> {
    if rolls.len() < length.minimum() {
        return Err(DiceRefusal::TooFew);
    }
    if rolls.len() > MAX_THROWS {
        return Err(DiceRefusal::TooMany);
    }
    let mut valid = true;
    for &throw in rolls {
        valid &= throw >= b'1' && throw <= b'6';
    }
    if !valid {
        return Err(DiceRefusal::InvalidThrow);
    }
    if bad_dice(rolls, length) {
        return Err(DiceRefusal::BadDice);
    }
    Ok(())
}

/// Eleven bits in order, starting at the first bit of the word. The checksum follows the entropy.
fn word_number(entropy: &[u8], checksum: u8, start: usize) -> usize {
    let mut number = 0;
    for bit in start..start + 11 {
        let byte = if bit / 8 < entropy.len() {
            entropy[bit / 8]
        } else {
            checksum
        };
        number = 2 * number + ((byte >> (7 - bit % 8)) & 1) as usize;
    }
    number
}

// Keep the load and the selection distinct. Inlining the mask lets the optimizer skip loads for
// words other than the one selected.
#[inline(never)]
fn masked_word(word: u64, mask: u64) -> u64 {
    word & mask
}

/// Reads all entries in the same order regardless of the chosen word. Each entry is the ASCII
/// letters as a big-endian integer, with any leading zero bytes left out of the sentence.
fn packed_word(number: usize) -> u64 {
    let mut word = 0;
    for i in 0..2048 {
        let mask = 0u64.wrapping_sub((i == number) as u64);
        word |= masked_word(WORDS[i / 32][i % 32], mask);
    }
    word
}

/// Writes the BIP-39 words of 16 or 32 bytes of entropy, and returns how many there are.
pub(crate) fn words_of(entropy: &[u8], words: &mut [u64; 24]) -> usize {
    let count = entropy.len() / 4 * 3;
    let checksum = sha256(entropy);
    for i in 0..count {
        words[i] = packed_word(word_number(entropy, checksum[0], 11 * i));
    }
    count
}

/// The BIP-39 sentence of the SHA-256 digest of the throws. One packed word per entry, followed by
/// twelve zero entries for a short sentence. The caller erases the output, input and used stack.
pub fn words_from_dice(
    rolls: &[u8],
    length: DiceLength,
    words: &mut [u64; 24],
) -> Result<(), DiceRefusal> {
    *words = [0; 24];
    check(rolls, length)?;
    let mut digest = sha256(rolls);
    let entropy = match length {
        DiceLength::Twelve => &digest[..16],
        DiceLength::TwentyFour => &digest[..],
    };
    words_of(entropy, words);
    // The caller also wipes the stack, including the hash state and any compiler copies.
    digest = [0; 32];
    let _ = digest;
    Ok(())
}
