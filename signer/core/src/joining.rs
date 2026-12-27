//! Joining the parts of a file that come from QR codes.

// The translation has no model of `enumerate`.
#![allow(clippy::needless_range_loop)]

use crate::bbqr::{data_byte, data_size, read_header, Encoding, Header, HEADER, MAX_PARTS};
use crate::Refusal;

/// The most bytes that the parts of a file can have together.
pub const MAX_JOINED: usize = 262_144;

/// Takes the parts of one PSBT file, in any order and as often as they come.
///
/// It is large. Keep it in one place, and use [`Joiner::clear`] before the next file.
pub struct Joiner {
    /// Each part is at its place in the file. As long as only the last part is here, nobody knows its
    /// place, and it is at the start.
    bytes: [u8; MAX_JOINED],
    seen: [bool; MAX_PARTS],
    encoding: Encoding,
    /// How many parts the file has. 0 if there is no part yet.
    total: usize,
    /// The size of each part but the last one. 0 if only the last one is here.
    size: usize,
    /// The size of the last part. 0 if it is not here.
    last: usize,
}

impl Joiner {
    #[allow(clippy::new_without_default)]
    pub const fn new() -> Self {
        Joiner {
            bytes: [0; MAX_JOINED],
            seen: [false; MAX_PARTS],
            encoding: Encoding::Hex,
            total: 0,
            size: 0,
            last: 0,
        }
    }

    /// Forgets all parts.
    pub fn clear(&mut self) {
        self.seen = [false; MAX_PARTS];
        self.total = 0;
        self.size = 0;
        self.last = 0;
    }

    /// Forgets all parts, and lends their memory for another use. A small device has no other memory of
    /// this size, and never needs both at once.
    pub fn lend(&mut self) -> &mut [u8] {
        self.clear();
        &mut self.bytes
    }

    /// Takes the text of a QR code. If it does not belong to the parts that are here, it is refused, and
    /// the others stay.
    pub fn add(&mut self, text: &[u8]) -> Result<(), Refusal> {
        let header = read_header(text)?;
        let data = &text[HEADER..];
        let size = data_size(header.encoding, data)?;
        if !self.same_file(header) || !self.right_size(header, size) {
            return Err(Refusal::CodeOfOtherFile);
        }
        if !fits(header, size) {
            return Err(Refusal::CodesTooLarge);
        }
        if self.seen[header.index] {
            let place = header.index * self.size;
            if !is_there(&self.bytes, place, header.encoding, data, size) {
                return Err(Refusal::CodeOfOtherFile);
            }
            return Ok(());
        }
        self.take(header, data, size);
        Ok(())
    }

    fn same_file(&self, header: Header) -> bool {
        self.total == 0 || self.total == header.total && self.encoding == header.encoding
    }

    /// All parts but the last one have the same size, and the last one is not larger. A part that is
    /// here has the size that it had.
    fn right_size(&self, header: Header, size: usize) -> bool {
        if header.index + 1 == header.total {
            (self.last == 0 || size == self.last) && (self.size == 0 || size <= self.size)
        } else {
            (self.size == 0 || size == self.size) && size >= self.last
        }
    }

    /// Takes a part that is not here yet.
    fn take(&mut self, header: Header, data: &[u8], size: usize) {
        self.encoding = header.encoding;
        self.total = header.total;
        if header.index + 1 == header.total {
            self.last = size;
        } else {
            if self.size == 0 {
                bring(&mut self.bytes, (header.total - 1) * size, self.last);
            }
            self.size = size;
        }
        let place = header.index * self.size;
        put(&mut self.bytes, place, header.encoding, data, size);
        self.seen[header.index] = true;
    }

    /// How many parts the file has, or 0 if no part is here.
    pub fn total(&self) -> usize {
        self.total
    }

    /// How many parts are not here.
    pub fn missing(&self) -> usize {
        let mut missing = 0;
        for i in 0..self.total {
            if !self.seen[i] {
                missing += 1;
            }
        }
        missing
    }

    /// The bytes of all parts, once every part is here.
    pub fn joined(&self) -> Option<&[u8]> {
        if self.total == 0 || self.missing() != 0 {
            None
        } else {
            Some(&self.bytes[..(self.total - 1) * self.size + self.last])
        }
    }

    /// Whether the bytes are a compressed file.
    pub fn is_compressed(&self) -> bool {
        self.encoding == Encoding::Zlib
    }
}

/// Whether all parts fit into the memory, if this one is not the last and tells their size.
fn fits(header: Header, size: usize) -> bool {
    header.index + 1 == header.total || size <= MAX_JOINED / header.total
}

/// Writes the bytes of a part to their place.
fn put(bytes: &mut [u8; MAX_JOINED], place: usize, encoding: Encoding, data: &[u8], size: usize) {
    for i in 0..size {
        bytes[place + i] = data_byte(encoding, data, i);
    }
}

/// Copies the first bytes to `place`, which is behind them.
fn bring(bytes: &mut [u8; MAX_JOINED], place: usize, size: usize) {
    for i in 0..size {
        bytes[place + i] = bytes[i];
    }
}

fn is_there(
    bytes: &[u8; MAX_JOINED],
    place: usize,
    encoding: Encoding,
    data: &[u8],
    size: usize,
) -> bool {
    let mut same = true;
    for i in 0..size {
        if bytes[place + i] != data_byte(encoding, data, i) {
            same = false;
        }
    }
    same
}
