//! A firmware image for a Coldcard: what its header says, and what its signature is about.
//!
//! The hardware tables are in `../../REPORT.md` and `../../docs/coldcard-mk4.md`.

// The translator does not know `is_multiple_of` and `contains`.
#![allow(clippy::manual_is_multiple_of, clippy::manual_range_contains)]

use crate::hash::Hasher;
use crate::problem::Problem;
use crate::sha256::Sha256;

/// Where the header is in an image.
pub const HEADER_AT: usize = 0x3f80;
pub const HEADER_SIZE: usize = 128;
/// The signature is the second half of the header. It is about everything in the image but itself.
const SIGNATURE_AT: usize = 0x3fc0;
const SIGNATURE_IN_HEADER: usize = 64;
const CODE_AT: usize = 0x4000;

/// The limits of the boot program for the length of an image, and what it must be a multiple of.
pub const SHORTEST: u32 = 0x4_0000;
pub const LONGEST: u32 = 0x1e_0000;
const LENGTH_STEP: u32 = 512;

const MAGIC: u32 = 0xcc00_1234;
/// With this bit an image forbids every older one for good.
const HIGH_WATER: u32 = 1;

/// The Coldcard on which the updater is running.
#[derive(Clone, Copy)]
pub enum Model {
    Q,
    Mk4,
}

impl Model {
    /// The compatibility bit an image must set for this device.
    pub fn hardware_bit(self) -> u32 {
        match self {
            Model::Q => 0x10,
            Model::Mk4 => 0x08,
        }
    }
}

/// The keys that the boot program knows: x and y of each point. Everybody has the private key of the
/// first one, which the vendor publishes for developers. The others are the vendor's own.
#[rustfmt::skip]
const KEYS: [[u8; 64]; 6] = [
    [
        0xb4, 0xcb, 0x41, 0x26, 0xf7, 0xe1, 0x6c, 0xf3, 0x8f, 0xf2, 0xb4, 0x71, 0x1d, 0xfb, 0x23, 0x01,
        0x0d, 0x76, 0xd6, 0x66, 0xa7, 0x8a, 0xa3, 0x6c, 0x9b, 0x53, 0xf9, 0xf6, 0x7b, 0x58, 0x18, 0x05,
        0x58, 0x0b, 0x3b, 0xe9, 0x31, 0xc4, 0x9f, 0xb8, 0x44, 0x04, 0x3c, 0x11, 0x96, 0x08, 0x0f, 0x47,
        0x81, 0x25, 0xed, 0x37, 0x7a, 0x23, 0x9e, 0x4a, 0xaf, 0xb7, 0x18, 0x38, 0xba, 0x38, 0x04, 0xda,
    ],
    [
        0xd6, 0xa2, 0xc8, 0x1d, 0x1c, 0x81, 0x5e, 0xdf, 0xa6, 0x0c, 0x29, 0x6d, 0xb8, 0x57, 0x8f, 0x8d,
        0x5e, 0x29, 0x69, 0x92, 0xce, 0xd1, 0x78, 0xc1, 0x7b, 0x20, 0xd7, 0x31, 0x7b, 0xa1, 0x96, 0xb5,
        0x3d, 0xef, 0x1b, 0x0c, 0xaa, 0x79, 0x1a, 0xc3, 0x45, 0x58, 0xc4, 0xc8, 0x8a, 0x2d, 0xeb, 0xff,
        0xfe, 0x9b, 0x82, 0x01, 0x87, 0x5f, 0x5e, 0xbc, 0x96, 0xa5, 0xe5, 0x4f, 0xc7, 0x68, 0xfe, 0x9f,
    ],
    [
        0x42, 0xef, 0x66, 0x01, 0x56, 0xc4, 0xcf, 0x95, 0xf4, 0xb5, 0xf0, 0x38, 0x64, 0x11, 0x26, 0xc5,
        0x99, 0x39, 0xc1, 0x66, 0x32, 0x06, 0x12, 0x14, 0x4c, 0x25, 0x9c, 0x68, 0x35, 0x8c, 0xd3, 0xba,
        0x24, 0x78, 0xde, 0x8c, 0x52, 0xab, 0xdf, 0x6c, 0xb8, 0xbf, 0x09, 0x78, 0x03, 0xbb, 0x63, 0x3a,
        0x11, 0x01, 0xd9, 0x0e, 0xa4, 0x7a, 0x73, 0x8f, 0xbf, 0x18, 0x3b, 0x7f, 0xf0, 0x0a, 0x7b, 0xc8,
    ],
    [
        0x67, 0x60, 0x54, 0x56, 0x82, 0x0c, 0xec, 0xc5, 0x1d, 0xbc, 0x82, 0x08, 0x16, 0xc1, 0x39, 0xef,
        0xf5, 0xbf, 0xba, 0x32, 0x7c, 0xce, 0x5f, 0xe3, 0x74, 0x1e, 0x62, 0xd7, 0xe9, 0xfc, 0xc5, 0x4c,
        0x8a, 0xe8, 0x11, 0x8d, 0xc3, 0xad, 0xc2, 0x13, 0x92, 0x29, 0x4f, 0x2a, 0xea, 0xd2, 0xf8, 0xa4,
        0xc4, 0xd5, 0x7c, 0xfe, 0x12, 0x05, 0x45, 0x3b, 0x54, 0x89, 0x59, 0x07, 0xda, 0xd6, 0xd7, 0x88,
    ],
    [
        0x43, 0xb1, 0xcf, 0x37, 0xd2, 0x7c, 0x89, 0x1f, 0x5b, 0xfe, 0xac, 0xf3, 0xba, 0x33, 0xfc, 0x95,
        0x81, 0xd9, 0xe7, 0xdd, 0x25, 0x95, 0xef, 0x14, 0xdd, 0xef, 0x97, 0xbb, 0x33, 0xf3, 0xd8, 0xa7,
        0x34, 0x2b, 0x7a, 0x97, 0xba, 0xb3, 0xaa, 0x73, 0xe7, 0x9d, 0x41, 0x32, 0xd8, 0xfc, 0xa1, 0x17,
        0x66, 0xb5, 0x0b, 0xfe, 0x63, 0x40, 0x21, 0x89, 0xc9, 0x92, 0x7b, 0x8e, 0x72, 0xdf, 0x0b, 0x59,
    ],
    [
        0xd0, 0x5c, 0xdc, 0x76, 0x16, 0x30, 0xdd, 0x30, 0xc2, 0x80, 0xf1, 0x56, 0x26, 0x5c, 0xa8, 0x61,
        0xd7, 0x4f, 0x69, 0x69, 0xe5, 0xb8, 0x57, 0x3d, 0x35, 0xe2, 0x2a, 0x58, 0xdd, 0xce, 0x9a, 0xc6,
        0x45, 0xa9, 0x1c, 0x2b, 0x0c, 0x01, 0xfc, 0x8e, 0xbf, 0x3f, 0x51, 0x13, 0x80, 0x7e, 0x7c, 0x13,
        0xd5, 0x4f, 0x4b, 0x5e, 0x9b, 0x4c, 0x9b, 0xd5, 0x9e, 0x1d, 0xd8, 0xe0, 0xad, 0xc0, 0x46, 0x22,
    ],
];

/// Checks signatures of images.
pub trait Verifier {
    /// Whether `signature`, r and s in 32 bytes each, is an ECDSA signature of `digest` by the owner of
    /// `key`, x and y in 32 bytes each. Unlike in Bitcoin, s may be the higher of its two values.
    fn verify(&self, key: &[u8; 64], digest: &[u8; 32], signature: &[u8; 64]) -> bool;
}

/// What the user is told about an image.
#[derive(Clone, Copy)]
pub struct Image {
    /// Which of the keys has signed it.
    pub key: u32,
    pub length: u32,
    /// Letters, and zeros behind them.
    pub version: [u8; 8],
    /// Year, month, day, hour, minute and second, two decimal digits in each byte, and two bytes more.
    pub date: [u8; 8],
    /// Whether the boot program will never again accept an older image after this one.
    pub forbids_older: bool,
}

impl Image {
    /// Whether the vendor has signed it, and not just anybody.
    pub fn official(&self) -> bool {
        self.key != 0
    }

    /// Whether it was made before another one.
    pub fn older_than(&self, date: &[u8; 8]) -> bool {
        u64::from_be_bytes(self.date) < u64::from_be_bytes(*date)
    }
}

/// Reads an image from its first byte to its last.
#[derive(Clone, Copy)]
pub(crate) struct Reading {
    pub(crate) length: u32,
    header: [u8; HEADER_SIZE],
    signed: Hasher<Sha256, 64>,
}

impl Reading {
    pub(crate) fn new() -> Self {
        Reading {
            length: 0,
            header: [0; HEADER_SIZE],
            signed: Hasher::new(Sha256::new()),
        }
    }

    pub(crate) fn add(&mut self, byte: u8) {
        let at = self.length as usize;
        if at < HEADER_AT || at >= CODE_AT {
            self.signed.add(byte);
        } else {
            self.header[at - HEADER_AT] = byte;
            if at < SIGNATURE_AT {
                self.signed.add(byte);
            }
        }
        self.length += 1;
    }

    /// What this image is. Refuses one that the boot program would not start on this device, and one
    /// from anybody that forbids the official ones.
    pub(crate) fn image(&self, model: Model) -> Result<Image, Problem> {
        if self.number(0) != MAGIC {
            return Err(Problem::NoFirmware);
        }
        if self.length < SHORTEST || self.length > LONGEST || self.length % LENGTH_STEP != 0 {
            return Err(Problem::Length);
        }
        if self.number(24) != self.length {
            return Err(Problem::Length);
        }
        if self.number(32) & model.hardware_bit() == 0 {
            return Err(Problem::OtherDevice);
        }
        let key = self.number(20);
        if key as usize >= KEYS.len() {
            return Err(Problem::UnknownKey);
        }
        let forbids_older = self.number(28) & HIGH_WATER != 0;
        if key == 0 && forbids_older {
            return Err(Problem::ForbidsOlder);
        }
        Ok(Image {
            key,
            length: self.length,
            version: self.eight(12),
            date: self.eight(4),
            forbids_older,
        })
    }

    /// Whether another reading gave the same image, up to two images with the same hash.
    pub(crate) fn same_as(&self, other: &Reading) -> bool {
        self.length == other.length
            && self.header.as_slice() == other.header.as_slice()
            && self.signed.finish_twice().as_slice() == other.signed.finish_twice().as_slice()
    }

    /// Whether the owner of this key has signed the image.
    pub(crate) fn signed_by<V: Verifier>(&self, verifier: &V, key: u32) -> bool {
        let mut signature = [0; 64];
        signature.copy_from_slice(&self.header[SIGNATURE_IN_HEADER..]);
        verifier.verify(&KEYS[key as usize], &self.signed.finish_twice(), &signature)
    }

    fn number(&self, at: usize) -> u32 {
        u32::from_le_bytes([
            self.header[at],
            self.header[at + 1],
            self.header[at + 2],
            self.header[at + 3],
        ])
    }

    fn eight(&self, at: usize) -> [u8; 8] {
        let mut bytes = [0; 8];
        bytes.copy_from_slice(&self.header[at..at + 8]);
        bytes
    }
}
