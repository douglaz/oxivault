//! HMAC (RFC 2104) and PBKDF2 (RFC 8018), both with SHA-512.
//!
//! These handle secrets. The only branches and memory indexes in them, and in SHA-512, depend on
//! lengths and on counters, never on the bytes of a key or message.

use crate::hash::{sha512, Hasher};
use crate::sha512::Sha512;

/// The length of a block of SHA-512.
const BLOCK: usize = 128;

/// An HMAC that has taken in its key and the start of a message. A copy can go on with another
/// message.
#[derive(Clone, Copy)]
pub(crate) struct Hmac {
    inner: Hasher<Sha512, BLOCK>,
    outer: Hasher<Sha512, BLOCK>,
}

impl Hmac {
    pub(crate) fn new(key: &[u8]) -> Self {
        let block = key_block(key);
        let mut inner = Hasher::new(Sha512::new());
        inner.update(&mask(&block, 0x36));
        let mut outer = Hasher::new(Sha512::new());
        outer.update(&mask(&block, 0x5c));
        Hmac { inner, outer }
    }

    /// Adds `bytes` to the message.
    pub(crate) fn update(&mut self, bytes: &[u8]) {
        self.inner.update(bytes);
    }

    pub(crate) fn finish(self) -> [u8; 64] {
        let mut outer = self.outer;
        outer.update(&self.inner.finish());
        outer.finish()
    }
}

/// The key with zeros behind it. A key that is longer than a block is hashed first.
fn key_block(key: &[u8]) -> [u8; BLOCK] {
    let mut block = [0; BLOCK];
    if key.len() > BLOCK {
        block[..64].copy_from_slice(&sha512(key));
    } else {
        block[..key.len()].copy_from_slice(key);
    }
    block
}

fn mask(block: &[u8; BLOCK], with: u8) -> [u8; BLOCK] {
    let mut masked = [0; BLOCK];
    for i in 0..BLOCK {
        masked[i] = block[i] ^ with;
    }
    masked
}

/// HMAC-SHA512.
pub fn hmac_sha512(key: &[u8], message: &[u8]) -> [u8; 64] {
    let mut keyed = Hmac::new(key);
    keyed.update(message);
    keyed.finish()
}

/// The first 64 bytes of PBKDF2-HMAC-SHA512, which are its first block. The salt is `label` with `salt`
/// behind it. RFC 8018 wants at least one iteration, and none counts as one.
pub fn pbkdf2_hmac_sha512(password: &[u8], label: &[u8], salt: &[u8], iterations: u32) -> [u8; 64] {
    let keyed = Hmac::new(password);
    let mut first = keyed;
    first.update(label);
    first.update(salt);
    first.update(&1u32.to_be_bytes());
    let mut last = first.finish();
    let mut sum = last;
    for _ in 1..iterations {
        let mut next = keyed;
        next.update(&last);
        last = next.finish();
        sum = xor(&sum, &last);
    }
    sum
}

fn xor(a: &[u8; 64], b: &[u8; 64]) -> [u8; 64] {
    let mut both = [0; 64];
    for i in 0..64 {
        both[i] = a[i] ^ b[i];
    }
    both
}
