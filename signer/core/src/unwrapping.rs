//! Takes the image out of a DfuSe file (ST UM0391), which comes in pieces of any size.
//!
//! Such a file has a head, the image, and a tail with a check sum over everything before. Here it has
//! one image for one place, as the vendor publishes them. The head tells the sizes several times, and
//! all of them must agree with the size of the file.

use crate::problem::Problem;

/// 11 bytes about the file, 274 about the target, and 8 about its one element, the image.
pub(crate) const HEAD: usize = 293;
pub(crate) const TAIL: usize = 16;
/// The check sum itself, at the end of the tail.
const SUM: u32 = 4;
/// Where the image belongs.
const FLASH: u32 = 0x0802_0000;

#[derive(Clone, Copy)]
pub(crate) struct Unwrapper {
    size: u32,
    /// How many bytes have come.
    taken: u32,
    head: [u8; HEAD],
    tail: [u8; TAIL],
    sum: u32,
}

impl Unwrapper {
    /// For a file of this size, which must have room for the head and the tail.
    pub(crate) fn new(size: u32) -> Self {
        Unwrapper {
            size,
            taken: 0,
            head: [0; HEAD],
            tail: [0; TAIL],
            sum: 0xffff_ffff,
        }
    }

    /// How many bytes are still to come.
    pub(crate) fn missing(&self) -> u32 {
        self.size - self.taken
    }

    /// Takes the next byte. Gives it back if it is one of the image.
    pub(crate) fn add(&mut self, byte: u8) -> Option<u8> {
        let at = self.taken as usize;
        let tail = self.size as usize - TAIL;
        if self.taken < self.size - SUM {
            self.sum = add_to_sum(self.sum, byte);
        }
        self.taken += 1;
        if at < HEAD {
            self.head[at] = byte;
            None
        } else if at < tail {
            Some(byte)
        } else {
            self.tail[at - tail] = byte;
            None
        }
    }

    /// Whether the whole file has come, and is what it should be.
    pub(crate) fn finish(&self) -> Result<(), Problem> {
        if self.taken != self.size {
            return Err(Problem::Incomplete);
        }
        if !self.fits() {
            return Err(Problem::NoDfuSe);
        }
        if self.number(285) != FLASH {
            return Err(Problem::OtherPlace);
        }
        let sum = u32::from_le_bytes([self.tail[12], self.tail[13], self.tail[14], self.tail[15]]);
        if sum != self.sum {
            return Err(Problem::CheckSum);
        }
        Ok(())
    }

    /// Whether the head and the tail are those of a file of this size, with one image.
    fn fits(&self) -> bool {
        let before_tail = self.size - TAIL as u32;
        is(&self.head[..6], b"DfuSe\x01")
            && self.number(6) == before_tail
            && self.head[10] == 1
            && is(&self.head[11..17], b"Target")
            && self.number(277) == before_tail - 285
            && self.number(281) == 1
            && self.number(289) == before_tail - HEAD as u32
            && is(&self.tail[6..12], b"\x1a\x01UFD\x10")
    }

    fn number(&self, at: usize) -> u32 {
        u32::from_le_bytes([
            self.head[at],
            self.head[at + 1],
            self.head[at + 2],
            self.head[at + 3],
        ])
    }
}

fn is(bytes: &[u8], expected: &[u8]) -> bool {
    bytes == expected
}

/// CRC-32 (IEEE 802.3), the lowest bit of a byte first.
fn add_to_sum(sum: u32, byte: u8) -> u32 {
    let mut sum = sum ^ byte as u32;
    for _ in 0..8u32 {
        let out = sum & 1;
        sum >>= 1;
        if out == 1 {
            sum ^= 0xedb8_8320;
        }
    }
    sum
}
