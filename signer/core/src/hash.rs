//! The hash functions that Bitcoin builds its IDs, digests, addresses and keys from.
//!
//! The running time depends on the length of a message, and not on its bytes. Nothing here erases its
//! input.

use crate::ripemd160::Ripemd160;
use crate::sha256::Sha256;
use crate::sha512::Sha512;

/// The step that mixes one block of `B` bytes into the state of a hash function.
pub(crate) trait Compress<const B: usize> {
    fn compress(&mut self, block: &[u8; B]);
}

/// Takes a message in pieces and feeds it to a hash function block by block.
#[derive(Clone, Copy)]
pub(crate) struct Hasher<C, const B: usize> {
    state: C,
    block: [u8; B],
    /// How many bytes of `block` are waiting. Always below `B`.
    filled: usize,
    /// Length of the message so far.
    length: u128,
}

impl<C: Compress<B>, const B: usize> Hasher<C, B> {
    pub(crate) fn new(state: C) -> Self {
        Hasher {
            state,
            block: [0; B],
            filled: 0,
            length: 0,
        }
    }

    fn push(&mut self, byte: u8) {
        self.block[self.filled] = byte;
        self.filled += 1;
        if self.filled == B {
            self.state.compress(&self.block);
            self.filled = 0;
        }
    }

    /// Adds `bytes` to the message.
    pub(crate) fn update(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.push(byte);
        }
        self.length = self.length.wrapping_add(bytes.len() as u128);
    }

    /// Adds one byte to the message.
    pub(crate) fn add(&mut self, byte: u8) {
        self.push(byte);
        self.length = self.length.wrapping_add(1);
    }

    /// The length of the message in bits. No message in memory comes near 2^128 bits.
    fn bits(&self) -> u128 {
        self.length.wrapping_mul(8)
    }

    /// Ends the message: a one bit, zeros up to the place of the length at the end of a block, and the
    /// length.
    fn pad(&mut self, length: &[u8]) {
        self.push(0x80);
        while self.filled != B - length.len() {
            self.push(0);
        }
        for &byte in length {
            self.push(byte);
        }
    }
}

impl Hasher<Sha512, 128> {
    /// The hash of the message.
    pub(crate) fn finish(mut self) -> [u8; 64] {
        self.pad(&self.bits().to_be_bytes());
        self.state.to_bytes()
    }
}

impl Hasher<Sha256, 64> {
    /// The hash of the message. The standard takes its length modulo 2^64.
    pub(crate) fn finish(mut self) -> [u8; 32] {
        self.pad(&(self.bits() as u64).to_be_bytes());
        self.state.to_bytes()
    }

    /// The hash of the hash of the message.
    pub(crate) fn finish_twice(self) -> [u8; 32] {
        sha256(&self.finish())
    }
}

/// SHA-256, as FIPS 180-4 defines it.
pub fn sha256(message: &[u8]) -> [u8; 32] {
    let mut hasher = Hasher::new(Sha256::new());
    hasher.update(message);
    hasher.finish()
}

/// SHA-512, as FIPS 180-4 defines it.
pub fn sha512(message: &[u8]) -> [u8; 64] {
    let mut hasher = Hasher::new(Sha512::new());
    hasher.update(message);
    hasher.finish()
}

/// RIPEMD-160.
pub fn ripemd160(message: &[u8]) -> [u8; 20] {
    let mut hasher = Hasher::new(Ripemd160::new());
    hasher.update(message);
    hasher.pad(&(hasher.bits() as u64).to_le_bytes());
    hasher.state.to_bytes()
}

/// SHA-256 twice: Bitcoin's HASH256.
pub fn hash256(message: &[u8]) -> [u8; 32] {
    let mut hasher = Hasher::new(Sha256::new());
    hasher.update(message);
    hasher.finish_twice()
}

/// RIPEMD-160 of SHA-256: Bitcoin's HASH160.
pub fn hash160(message: &[u8]) -> [u8; 20] {
    ripemd160(&sha256(message))
}
