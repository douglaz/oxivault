//! Splitting a file into parts for QR codes.

// The translation has no model of `div_ceil` and `contains`.
#![allow(clippy::manual_div_ceil, clippy::manual_range_contains)]

use crate::address::five_bits;
use crate::bbqr::{HEADER, MAX_LETTERS, MAX_PARTS};
use crate::Refusal;

const BASE_32: [u8; 32] = *b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567";
const BASE_36: [u8; 36] = *b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";

/// A PSBT file as a series of QR codes, in Base32.
pub struct Splitter<'a> {
    file: &'a [u8],
    /// The size of each part but the last one.
    size: usize,
    total: usize,
}

impl<'a> Splitter<'a> {
    /// Splits a file so that a code which holds this many letters has room for each part. All parts are
    /// about as large, so that none is harder to read than it has to be.
    pub fn new(file: &'a [u8], letters: usize) -> Result<Self, Refusal> {
        if file.is_empty() || letters < HEADER + 8 || letters > MAX_LETTERS {
            return Err(Refusal::OutOfRange);
        }
        // Five bytes fill eight letters.
        let most = (letters - HEADER) / 8 * 5;
        let fewest = (file.len() - 1) / most + 1;
        let size = (file.len() - 1) / fewest / 5 * 5 + 5;
        let total = (file.len() - 1) / size + 1;
        if total > MAX_PARTS {
            return Err(Refusal::CodesTooLarge);
        }
        Ok(Splitter { file, size, total })
    }

    /// How many parts there are.
    pub fn total(&self) -> usize {
        self.total
    }

    /// Writes the text of the part at position `index` to the start of `out`, and gives its length.
    pub fn part(&self, index: usize, out: &mut [u8]) -> Result<usize, Refusal> {
        if index >= self.total {
            return Err(Refusal::OutOfRange);
        }
        let data = self.data(index);
        let length = HEADER + (data.len() * 8 + 4) / 5;
        if out.len() < length {
            return Err(Refusal::OutputTooSmall);
        }
        write_header(self.total, index, out);
        write_data(data, out, length);
        Ok(length)
    }

    fn data(&self, index: usize) -> &[u8] {
        let start = index * self.size;
        if index + 1 == self.total {
            &self.file[start..]
        } else {
            &self.file[start..start + self.size]
        }
    }
}

fn write_header(total: usize, index: usize, out: &mut [u8]) {
    out[0] = b'B';
    out[1] = b'$';
    out[2] = b'2';
    out[3] = b'P';
    out[4] = BASE_36[total / 36];
    out[5] = BASE_36[total % 36];
    out[6] = BASE_36[index / 36];
    out[7] = BASE_36[index % 36];
}

/// Writes the data in Base32 behind the header, up to `length`.
fn write_data(data: &[u8], out: &mut [u8], length: usize) {
    for i in HEADER..length {
        out[i] = BASE_32[five_bits(data, i - HEADER) as usize];
    }
}
