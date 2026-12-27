//! Amounts, paths and data as the user reads them.

// The translation has no model of `is_multiple_of` and `enumerate`.
#![allow(clippy::manual_is_multiple_of, clippy::needless_range_loop)]

use crate::address::Text;
use crate::derive::KeyPath;

const SATOSHIS: u64 = 100_000_000;
const HEX: [u8; 16] = *b"0123456789abcdef";

/// An amount in bitcoins, always with all eight decimals.
pub fn amount_text(satoshis: u64) -> Text {
    let mut text = Text::new();
    push_number(&mut text, satoshis / SATOSHIS);
    text.push(b'.');
    push_digits(&mut text, satoshis, 8);
    push_all(&mut text, b" BTC");
    text
}

/// The whole path of a key, with purpose 84 or 86. An `h` marks the hardened steps.
pub fn path_text(path: KeyPath) -> Text {
    let mut text = Text::new();
    push_all(
        &mut text,
        if path.taproot {
            b"m/86h/1h/"
        } else {
            b"m/84h/1h/"
        },
    );
    push_number(&mut text, path.account as u64);
    push_all(&mut text, if path.change { b"h/1/" } else { b"h/0/" });
    push_number(&mut text, path.index as u64);
    text
}

/// Adds some words that are always the same.
pub(crate) fn push_all(text: &mut Text, letters: &[u8]) {
    for &byte in letters {
        text.push(byte);
    }
}

/// Adds a number in decimal.
pub(crate) fn push_number(text: &mut Text, number: u64) {
    push_digits(text, number, digit_count(number));
}

/// Adds the last `count` decimal digits of a number, with zeros in front if it has fewer.
fn push_digits(text: &mut Text, number: u64, count: usize) {
    for i in 0..count {
        text.push(digit(number, count - 1 - i));
    }
}

/// The digit with `place` digits behind it.
fn digit(number: u64, place: usize) -> u8 {
    let mut rest = number;
    for _ in 0..place {
        rest /= 10;
    }
    b'0' + (rest % 10) as u8
}

fn digit_count(number: u64) -> usize {
    let mut count = 1;
    let mut rest = number / 10;
    while rest > 0 {
        rest /= 10;
        count += 1;
    }
    count
}

/// How many pieces of `size` a text of this length has. The last one may be shorter.
pub(crate) fn piece_count(length: usize, size: usize) -> usize {
    if length % size == 0 {
        length / size
    } else {
        length / size + 1
    }
}

/// The piece at position `n`, which must be there.
pub(crate) fn piece(text: &[u8], size: usize, n: usize) -> Text {
    let start = size * n;
    let mut piece = Text::new();
    for i in 0..size {
        if i < text.len() - start {
            piece.push(text[start + i]);
        }
    }
    piece
}

/// The same with a space after every four characters, which helps to compare them.
pub(crate) fn spaced(text: &[u8]) -> Text {
    let mut spaced = Text::new();
    for i in 0..text.len() {
        if i > 0 && i % 4 == 0 {
            spaced.push(b' ');
        }
        spaced.push(text[i]);
    }
    spaced
}

/// The piece of eight bytes at position `n`, which must be there, as hexadecimal digits.
pub(crate) fn hex_piece(data: &[u8], n: usize) -> Text {
    let start = 8 * n;
    let mut text = Text::new();
    for i in 0..8 {
        if i < data.len() - start {
            let byte = data[start + i];
            text.push(HEX[(byte >> 4) as usize]);
            text.push(HEX[(byte & 15) as usize]);
        }
    }
    text
}
