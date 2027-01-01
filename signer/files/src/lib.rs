//! How a card keeps its files: FAT12, FAT16 and FAT32, with long names (Microsoft's "FAT32 File System
//! Specification", version 1.03). Only the topmost folder counts.
//!
//! [`Volume`] reads. Whoever needs to add a file has a [`Store`] as well, and then [`Volume::create`]. The
//! updater of the firmware has none, so it cannot write to a card.
//!
//! A card can say anything. Whatever it says, nothing here panics or goes on for ever.
#![no_std]
#![forbid(unsafe_code)]

mod read;
mod write;

pub use read::{Entry, File, Reader, Volume};
pub use write::{Store, WriteError};

/// The bytes of a block of a card.
pub const BLOCK: usize = 512;
pub type Block = [u8; BLOCK];

/// The bytes of an entry in a folder.
const ENTRY: usize = 32;
/// More entries than this are not looked at. It is the limit of FAT32 for one folder.
const ENTRIES: u32 = 65_536;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CardError {
    /// There is none.
    Missing,
    /// It does not answer, or not as a memory card does.
    Strange,
    /// It wants a password.
    Locked,
    /// It cannot be read or written.
    Broken,
    /// It keeps its files in a way that is not known here.
    Format,
}

/// Something that has numbered blocks.
pub trait Blocks {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError>;
}

/// A card, and what happens after each of its blocks.
pub struct Fed<C, F>(pub C, pub F);

impl<C: Blocks, F: Fn()> Blocks for Fed<C, F> {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        self.0.block(number, bytes)?;
        self.1();
        Ok(())
    }
}

impl<C: Store, F: Fn()> Store for Fed<C, F> {
    fn write(&mut self, number: u32, bytes: &Block) -> Result<(), CardError> {
        self.0.write(number, bytes)?;
        self.1();
        Ok(())
    }
}

fn half(bytes: &[u8], at: usize) -> u32 {
    u16::from_le_bytes([bytes[at], bytes[at + 1]]) as u32
}

fn word(bytes: &[u8], at: usize) -> u32 {
    half(bytes, at) | half(bytes, at + 2) << 16
}
