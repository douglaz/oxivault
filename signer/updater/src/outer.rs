//! Stores words in the outer memory, and reads them, with the pauses that it needs.
//!
//! The memory refreshes itself only while it is not in use, and must be in use for no more than 8
//! microseconds at a time (AP Memory's data sheet of the APS6404L, tCEM). The controller of the chip
//! ends a use only when no access comes for 16 cycles of the memory's clock (RM0432, OCTOSPI, "Memory
//! mapped mode"), and the part then wants 50 ns (tCPH). CatCard found on a real Coldcard that without
//! pauses the memory loses data.

/// So many words go in one use. A word takes 8 cycles of 60 MHz and the start of a use 14, which makes
/// 2.4 microseconds.
pub const BURST: u32 = 16;
/// 16 cycles and 50 ns are 38 cycles of the core at 120 MHz. This is twice as much.
const PAUSE: u32 = 80;

/// The memory itself. A place is the number of a word.
pub trait Bus {
    fn store(&mut self, place: usize, word: u32);
    fn load(&mut self, place: usize) -> u32;
    /// Leaves the memory alone for at least this many cycles of the core's clock.
    fn pause(&mut self, cycles: u32);
}

pub struct Outer<B> {
    bus: B,
    /// How many words this use of the memory has had, over all calls.
    used: u32,
}

impl<B: Bus> Outer<B> {
    pub fn new(bus: B) -> Self {
        Outer { bus, used: BURST }
    }

    pub fn into_bus(self) -> B {
        self.bus
    }

    /// `place` counts bytes, and is a multiple of 4.
    pub fn store(&mut self, place: u32, words: &[u32]) {
        self.end();
        for (i, &word) in words.iter().enumerate() {
            self.next();
            self.bus.store(place as usize / 4 + i, word);
        }
        self.end();
    }

    pub fn load(&mut self, place: u32, words: &mut [u32]) {
        self.end();
        for (i, word) in words.iter_mut().enumerate() {
            self.next();
            *word = self.bus.load(place as usize / 4 + i);
        }
        self.end();
    }

    /// Between storing and reading, and before anybody else uses the memory.
    fn end(&mut self) {
        self.used = 0;
        self.bus.pause(PAUSE);
    }

    fn next(&mut self) {
        if self.used == BURST {
            self.end();
        }
        self.used += 1;
    }
}
