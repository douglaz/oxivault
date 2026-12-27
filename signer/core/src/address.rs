//! Addresses of the test networks: what the user compares with what the payee gave them.

// The translation has no model of `div_ceil`, and of an iterator over a changing array.
#![allow(clippy::manual_div_ceil, clippy::needless_range_loop)]

use crate::hash::hash256;
use crate::Refusal;

/// The longest text that BIP-173 allows.
const MAX_TEXT: usize = 90;

/// A short text in ASCII, such as an address.
#[derive(Clone, Copy)]
pub struct Text {
    bytes: [u8; MAX_TEXT],
    length: usize,
}

impl Text {
    pub(crate) fn new() -> Self {
        Text {
            bytes: [0; MAX_TEXT],
            length: 0,
        }
    }

    pub(crate) fn push(&mut self, byte: u8) {
        self.bytes[self.length] = byte;
        self.length += 1;
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.length]
    }
}

/// The address of a script, if it has one: P2PKH, P2SH, or a witness program.
pub fn address(script: &[u8]) -> Result<Text, Refusal> {
    if is_key_hash(script) {
        return Ok(base58_check(KEY_HASH, &script[3..23], 34));
    }
    if is_script_hash(script) {
        return Ok(base58_check(SCRIPT_HASH, &script[2..22], 35));
    }
    match witness_version(script) {
        Some(version) => Ok(segwit(version, &script[2..])),
        None => Err(Refusal::NoAddress),
    }
}

fn is_key_hash(script: &[u8]) -> bool {
    script.len() == 25
        && script[0] == 0x76
        && script[1] == 0xa9
        && script[2] == 0x14
        && script[23] == 0x88
        && script[24] == 0xac
}

fn is_script_hash(script: &[u8]) -> bool {
    script.len() == 23 && script[0] == 0xa9 && script[1] == 0x14 && script[22] == 0x87
}

/// The version of a witness program (BIP-141). Version 0 has two lengths, the others are open.
fn witness_version(script: &[u8]) -> Option<u8> {
    if script.len() < 4 || script.len() > 42 || script[1] as usize != script.len() - 2 {
        return None;
    }
    match script[0] {
        0 if script.len() == 22 || script.len() == 34 => Some(0),
        0x51..=0x60 => Some(script[0] - 0x50),
        _ => None,
    }
}

// ---- Base58Check ----

const KEY_HASH: u8 = 0x6f;
const SCRIPT_HASH: u8 = 0xc4;
const BASE58: [u8; 58] = *b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

/// The Base58Check form of a version byte and a hash of 20 bytes. For the versions above, the
/// number of digits is always the same, and `length` is that number.
fn base58_check(version: u8, payload: &[u8], length: usize) -> Text {
    let mut number = [0; 25];
    number[0] = version;
    number[1..21].copy_from_slice(payload);
    let check = hash256(&number[..21]);
    number[21..].copy_from_slice(&check[..4]);
    let mut text = Text::new();
    text.length = length;
    for i in 0..length {
        text.bytes[length - 1 - i] = BASE58[divide(&mut number)];
    }
    text
}

/// Divides the number, highest byte first, by 58 and returns the remainder.
fn divide(number: &mut [u8; 25]) -> usize {
    let mut rest = 0;
    for i in 0..25 {
        let part = rest * 256 + number[i] as usize;
        number[i] = (part / 58) as u8;
        rest = part % 58;
    }
    rest
}

// ---- Bech32 (BIP-173) and Bech32m (BIP-350) ----

const BECH32: [u8; 32] = *b"qpzry9x8gf2tvdw0s3jn54khce6mua7l";
const BECH32_CONSTANT: u32 = 1;
const BECH32M_CONSTANT: u32 = 0x2bc8_30a3;

/// The checksum of the text so far, and the text.
struct Encoder {
    text: Text,
    check: u32,
}

/// The address of a witness program: "tb1", the version, the program and the checksum.
fn segwit(version: u8, program: &[u8]) -> Text {
    // The checksum starts with the characters of "tb": their high bits, a zero, their low bits.
    let check = step(step(step(step(step(1, 3), 3), 0), 20), 2);
    let mut text = Text::new();
    text.push(b't');
    text.push(b'b');
    text.push(b'1');
    let mut encoder = Encoder { text, check };
    encoder.push(version);
    encoder.push_program(program);
    encoder.finish(if version == 0 {
        BECH32_CONSTANT
    } else {
        BECH32M_CONSTANT
    })
}

impl Encoder {
    /// Adds a value below 32.
    fn push(&mut self, value: u8) {
        self.check = step(self.check, value);
        self.text.push(BECH32[value as usize]);
    }

    /// Adds the bits of the program, five at a time, with zeros at the end.
    fn push_program(&mut self, program: &[u8]) {
        for i in 0..(program.len() * 8 + 4) / 5 {
            self.push(five_bits(program, i));
        }
    }

    fn finish(mut self, constant: u32) -> Text {
        let mut check = self.check;
        for _ in 0..6usize {
            check = step(check, 0);
        }
        check ^= constant;
        for i in 0..6usize {
            self.text
                .push(BECH32[(check >> (5 * (5 - i)) & 31) as usize]);
        }
        self.text
    }
}

/// The group of five bits at position `i`, from the highest bit of the first byte on, with zeros at the
/// end.
pub(crate) fn five_bits(program: &[u8], i: usize) -> u8 {
    let bit = 5 * i;
    let first = program[bit / 8] as u32;
    let second = if bit / 8 + 1 < program.len() {
        program[bit / 8 + 1] as u32
    } else {
        0
    };
    ((first * 256 + second) >> (11 - bit % 8) & 31) as u8
}

/// One step of the checksum: `bech32_polymod` of BIP-173 for one value.
fn step(check: u32, value: u8) -> u32 {
    let top = check >> 25;
    let mut check = (check & 0x1ff_ffff) << 5 ^ value as u32;
    for i in 0..5 {
        if top >> i & 1 == 1 {
            check ^= GENERATOR[i];
        }
    }
    check
}

const GENERATOR: [u32; 5] = [
    0x3b6a_57b2,
    0x2650_8e6d,
    0x1ea1_19fa,
    0x3d42_33dd,
    0x2a14_62b3,
];
