//! The outer memory: 8 MB of PSRAM, which the boot program has joined to the address space.
//!
//! The part has rules that this file does not keep, but its caller (`updater`'s `outer.rs`): it needs
//! pauses, and takes only whole words. There is no way here to store anything else than a whole word.

/// Without the 2 KB at the end, which the boot program keeps for itself.
pub const WORDS: usize = (0x80_0000 - 0x800) / 4;
const BASE: usize = 0x9000_0000;

pub struct Outer(pub(crate) ());

impl Outer {
    pub fn store(&mut self, place: usize, word: u32) {
        assert!(place < WORDS);
        // SAFETY: the address is aligned and inside of the outer memory, of which nothing else has a
        // part: this value is the only one, and the program is linked to the inner memory.
        unsafe { core::ptr::write_volatile((BASE as *mut u32).add(place), word) }
        nothing();
    }

    pub fn load(&mut self, place: usize) -> u32 {
        assert!(place < WORDS);
        // SAFETY: as in `store`. Any 32 bits are a number.
        unsafe { core::ptr::read_volatile((BASE as *const u32).add(place)) }
    }

    /// Does nothing for at least this many clock cycles, so that the part is not in use.
    pub fn pause(&mut self, cycles: u32) {
        for _ in 0..cycles {
            nothing();
        }
    }
}

/// The instruction that does nothing. One comes after every store, as the vendor's own program has it.
pub(crate) fn nothing() {
    // SAFETY: it does nothing.
    unsafe { core::arch::asm!("nop", options(nomem, nostack, preserves_flags)) }
}
