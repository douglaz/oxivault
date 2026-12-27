//! The watchdog: once started, it resets the chip unless it is fed, and only a reset stops it.
//!
//! Also the mark by which the program knows after a reset how far it had come. It is in a register that
//! keeps its value through every reset, but not without power.

use crate::reg::{IWDG_KR, IWDG_PR, IWDG_RLR, IWDG_SR, PWR_CR1, RCC_APB1ENR1, RCC_CSR, RTC_BKP0R};
use crate::time::Time;

const START: u32 = 0xcccc;
const UNLOCK: u32 = 0x5555;
const FEED: u32 = 0xaaaa;
/// 32 kHz / 64 / 2000: 4 seconds. The slowest and fastest that this clock may be makes it 3.7 to 4.4.
const DIVIDER: u32 = 4;
const COUNT: u32 = 2000;

/// Whoever has one can feed it. It is always possible to start it, and starting it takes the calls that
/// need a PIN away: see [`Machine::guard`](crate::Machine::guard).
#[derive(Clone, Copy)]
pub struct Watchdog(());

impl Watchdog {
    pub(crate) fn start(time: &Time) -> Self {
        IWDG_KR.write(START);
        IWDG_KR.write(UNLOCK);
        IWDG_PR.write(DIVIDER);
        IWDG_RLR.write(COUNT);
        IWDG_SR.wait(time, 7, 0, 10_000);
        IWDG_KR.write(FEED);
        Watchdog(())
    }

    pub fn feed(self) {
        IWDG_KR.write(FEED);
    }

    /// For a program that no longer knows. It does nothing to a watchdog that does not run.
    pub(crate) fn feed_if_running() {
        IWDG_KR.write(FEED);
    }
}

/// Whether the clock of the watchdog runs. The watchdog starts it, and nothing here stops it.
pub(crate) fn clock_runs() -> bool {
    RCC_CSR.read() >> 1 & 1 == 1
}

/// How far the normal part had come before the last reset.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mark {
    /// Nothing is known, or it was all right.
    None = 0,
    /// It was started, and did not end the way it should.
    Started = 0x5354_4152,
    /// The user wants the updater.
    Update = 0x5550_4441,
}

pub(crate) fn mark() -> Mark {
    open();
    let value = RTC_BKP0R.read();
    [Mark::Started, Mark::Update]
        .into_iter()
        .find(|m| *m as u32 == value)
        .unwrap_or(Mark::None)
}

pub(crate) fn set_mark(mark: Mark) {
    open();
    RTC_BKP0R.write(mark as u32);
    // Reading it back makes the write finish before anything else happens.
    RTC_BKP0R.read();
}

/// Gives access to the register: the clocks of its bus and of the power control, and its lock.
fn open() {
    RCC_APB1ENR1.set(1 << 28 | 1 << 10);
    RCC_APB1ENR1.read();
    PWR_CR1.set(1 << 8);
    PWR_CR1.read();
}

/// What started this program, as the chip has noted it.
#[cfg(feature = "usb")]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Cause {
    Watchdog,
    /// The program itself.
    Program,
    /// Mostly the power.
    Other,
}

/// The boot program may have wiped the notes, and then this is `Other`.
#[cfg(feature = "usb")]
pub(crate) fn cause() -> Cause {
    let notes = RCC_CSR.read();
    if notes >> 29 & 1 == 1 {
        Cause::Watchdog
    } else if notes >> 28 & 1 == 1 {
        Cause::Program
    } else {
        Cause::Other
    }
}
