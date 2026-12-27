//! One part of a file as the text of a QR code. See the public specification of BBQr by Coinkite.

// The translation has no model of `is_multiple_of` and `enumerate`.
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

use crate::Refusal;

/// The letters before the data of a part.
pub(crate) const HEADER: usize = 8;
/// More parts have no number of two digits.
pub(crate) const MAX_PARTS: usize = 1295;
/// The letters that the largest QR code holds.
pub(crate) const MAX_LETTERS: usize = 4296;

/// What a letter is worth that is no digit.
const NO_DIGIT: u8 = 255;

/// How a part holds its bytes.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Encoding {
    Hex,
    Base32,
    /// The whole file is compressed. The parts hold what comes out in Base32.
    Zlib,
}

/// What the first letters of a part say.
#[derive(Clone, Copy)]
pub(crate) struct Header {
    pub encoding: Encoding,
    /// How many parts the file has.
    pub total: usize,
    /// The position of this part, counted from 0. It is less than `total`.
    pub index: usize,
}

/// Reads the header of a part of a PSBT file.
pub(crate) fn read_header(text: &[u8]) -> Result<Header, Refusal> {
    if text.len() < HEADER || text[0] != b'B' || text[1] != b'$' {
        return Err(Refusal::NotBbqr);
    }
    let Some(encoding) = read_encoding(text[2]) else {
        return Err(Refusal::NotBbqr);
    };
    if text[3] != b'P' {
        return Err(Refusal::CodeNotPsbt);
    }
    let total = two_digits(text[4], text[5]);
    let index = two_digits(text[6], text[7]);
    if total > MAX_PARTS || index >= total {
        return Err(Refusal::NotBbqr);
    }
    Ok(Header {
        encoding,
        total,
        index,
    })
}

fn read_encoding(letter: u8) -> Option<Encoding> {
    match letter {
        b'H' => Some(Encoding::Hex),
        b'2' => Some(Encoding::Base32),
        b'Z' => Some(Encoding::Zlib),
        _ => None,
    }
}

/// A number to base 36, or one that is too large if a letter is no digit.
fn two_digits(high: u8, low: u8) -> usize {
    let high = digit_36(high);
    let low = digit_36(low);
    if high == NO_DIGIT || low == NO_DIGIT {
        MAX_PARTS + 1
    } else {
        36 * high as usize + low as usize
    }
}

fn digit_36(letter: u8) -> u8 {
    match letter {
        b'0'..=b'9' => letter - b'0',
        b'A'..=b'Z' => letter - b'A' + 10,
        _ => NO_DIGIT,
    }
}

fn digit_32(letter: u8) -> u8 {
    match letter {
        b'A'..=b'Z' => letter - b'A',
        b'2'..=b'7' => letter - b'2' + 26,
        _ => NO_DIGIT,
    }
}

/// How many bits a letter of the data stands for.
fn width(encoding: Encoding) -> usize {
    match encoding {
        Encoding::Hex => 4,
        _ => 5,
    }
}

fn digit(encoding: Encoding, letter: u8) -> u8 {
    match encoding {
        Encoding::Hex => {
            let digit = digit_36(letter);
            if digit < 16 {
                digit
            } else {
                NO_DIGIT
            }
        }
        _ => digit_32(letter),
    }
}

/// How many bytes the data of a part stands for. It is refused if it is not what this many bytes, and
/// at least one, are written as.
pub(crate) fn data_size(encoding: Encoding, data: &[u8]) -> Result<usize, Refusal> {
    if data.is_empty() || data.len() > MAX_LETTERS {
        return Err(Refusal::CodeDamaged);
    }
    let bits = data.len() * width(encoding);
    // The bits behind the last whole byte are fewer than a letter has, and all zero.
    let last = digit(encoding, data[data.len() - 1]);
    let mut good = bits >= 8 && bits % 8 < width(encoding) && last % (1 << (bits % 8)) == 0;
    for i in 0..data.len() {
        if digit(encoding, data[i]) == NO_DIGIT {
            good = false;
        }
    }
    if good {
        Ok(bits / 8)
    } else {
        Err(Refusal::CodeDamaged)
    }
}

/// The byte at position `i`. It lies in two or three letters.
pub(crate) fn data_byte(encoding: Encoding, data: &[u8], i: usize) -> u8 {
    let width = width(encoding);
    let bit = 8 * i;
    let at = bit / width;
    let first = digit(encoding, data[at]) as u32;
    let second = digit(encoding, data[at + 1]) as u32;
    let third = if at + 2 < data.len() {
        digit(encoding, data[at + 2]) as u32
    } else {
        0
    };
    let base = 1 << width;
    let three = (first * base + second) * base + third;
    (three >> (3 * width - 8 - bit % width) & 255) as u8
}
