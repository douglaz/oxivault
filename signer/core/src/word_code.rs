//! Seed words in a QR code, as the SeedQR specification writes them.
//!
//! A Standard SeedQR has the number of each word as four digits. A CompactSeedQR has the entropy.

// The translator models range loops and explicit comparisons.
#![allow(clippy::manual_range_contains, clippy::needless_range_loop)]

use crate::dice::words_of;
use crate::refusal::Refusal;
use crate::words::{check_end, find, Reading};

/// The number of a word, from the four digits that start here.
fn four_digits(code: &[u8], start: usize) -> Option<usize> {
    let mut number = 0;
    for i in start..start + 4 {
        if code[i] < b'0' || code[i] > b'9' {
            return None;
        }
        number = 10 * number + (code[i] - b'0') as usize;
    }
    if number < 2048 {
        Some(number)
    } else {
        None
    }
}

/// Reads the numbers of up to 24 words.
fn read_numbers(code: &[u8]) -> Result<Reading, Refusal> {
    let mut reading = Reading::new();
    for i in 0..code.len() / 4 {
        match four_digits(code, 4 * i) {
            Some(number) => reading.add(number),
            None => return Err(Refusal::NoWordCode),
        }
    }
    Ok(reading)
}

/// Reads the code of 12 or 24 words, and returns how many they are. One packed word per entry, as from
/// [`words_from_dice`](crate::words_from_dice). The caller erases the code, the words and the used
/// stack, also after a refusal.
pub fn words_from_code(code: &[u8], packed: &mut [u64; 24]) -> Result<usize, Refusal> {
    *packed = [0; 24];
    match code.len() {
        16 | 32 => Ok(words_of(code, packed)),
        48 | 96 => {
            let reading = read_numbers(code)?;
            check_end(&reading)?;
            Ok(words_of(&reading.entropy[..reading.filled], packed))
        }
        _ => Err(Refusal::NoWordCode),
    }
}

/// Writes the Standard SeedQR of up to 24 packed words, and returns its length.
pub fn code_from_words(packed: &[u64], code: &mut [u8; 96]) -> Result<usize, Refusal> {
    if packed.len() > 24 {
        return Err(Refusal::WordCount);
    }
    for i in 0..packed.len() {
        let number = match find(packed[i]) {
            Some(number) => number,
            None => return Err(Refusal::UnknownWord),
        };
        code[4 * i] = b'0' + (number / 1000) as u8;
        code[4 * i + 1] = b'0' + (number / 100 % 10) as u8;
        code[4 * i + 2] = b'0' + (number / 10 % 10) as u8;
        code[4 * i + 3] = b'0' + (number % 10) as u8;
    }
    Ok(4 * packed.len())
}
