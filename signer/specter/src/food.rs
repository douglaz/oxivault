//! What keeps the watchdog quiet.

use core::cell::Cell;
use oxivault_signer_disco::feed_watchdog;

/// While the program works, the watchdog gets something for each piece of work that was done, but only so
/// much until the program looks at the user's fingers again. A program that goes round in circles runs out
/// of it, even if it does work.
pub struct Food(Cell<u32>);

/// Enough for the longest work between two touches: checking and signing a file with 64 inputs, and looking
/// through the tables of a large card.
const PORTIONS: u32 = 400_000;

impl Food {
    pub fn new() -> Self {
        Food(Cell::new(PORTIONS))
    }

    /// Some work was done, which is worth so many portions.
    pub fn earned(&self, portions: u32) {
        if let Some(left) = self.0.get().checked_sub(portions) {
            self.0.set(left);
            feed_watchdog();
        }
    }

    /// The program waits for the user.
    pub fn refill(&self) {
        self.0.set(PORTIONS);
        feed_watchdog();
    }
}
