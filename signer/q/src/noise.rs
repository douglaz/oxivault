//! The chip's generator of random numbers (RM0432, chapter "True random number generator"). No key and
//! no nonce comes from here.

use crate::reg::{RCC_AHB2ENR, RNG_CR, RNG_DR, RNG_SR};
use crate::time::Time;

const ON: u32 = 1 << 2;
const READY: u32 = 1;
/// The generator's own tests: its clock and its noise, now and at any time since the start.
const WRONG: u32 = 1 << 1 | 1 << 2 | 1 << 5 | 1 << 6;
/// A word takes some microseconds, and the first one longer.
const PATIENCE: u32 = 1000;

/// Starts the generator with its clock, whatever ran before.
pub(crate) fn start(time: &Time) {
    time.clock_48();
    RCC_AHB2ENR.set(1 << 18);
    RCC_AHB2ENR.read();
    // Off and on again, so that no old fault is left.
    RNG_CR.write(0);
    RNG_SR.write(0);
    RNG_CR.write(ON);
}

/// 32 random bytes, or nothing if the generator finds a fault in itself, or gives a word twice.
pub(crate) fn noise(time: &Time) -> Option<[u8; 32]> {
    start(time);
    let mut bytes = [0; 32];
    // The first word is only there to compare the second one with.
    let mut last = word(time)?;
    for place in bytes.as_chunks_mut::<4>().0 {
        let next = word(time)?;
        if next == last {
            return None;
        }
        *place = next.to_le_bytes();
        last = next;
    }
    Some(bytes)
}

fn word(time: &Time) -> Option<u32> {
    let good = || RNG_SR.read() & WRONG == 0;
    let ready = RNG_SR.wait(time, READY, READY, PATIENCE) && good();
    let word = RNG_DR.read();
    // The manual wants a zero to be thrown away: it is what comes when there is no word.
    (ready && good() && word != 0).then_some(word)
}
