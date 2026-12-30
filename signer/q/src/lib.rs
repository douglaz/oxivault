//! The hardware of the Coldcard Q and Mk4, as far as the firmware needs it: time, display,
//! keyboard, card, scanner, the outer memory, the calls to the boot program, and the watchdog.
//!
//! This crate has all the `unsafe` code of the firmware. Most of it is adapted from CatCard (MIT, see
//! `../LICENSE-catcard`), commit b5da58f. The hardware tables are in `../../REPORT.md` and
//! `../../docs/coldcard-mk4.md`.
//!
//! Interrupts stay off, and nothing transfers data on its own. Every wait has an end.
#![no_std]

#[cfg_attr(feature = "mk4", path = "mk4/board.rs")]
mod board;
mod boot;
mod card;
#[cfg_attr(feature = "mk4", path = "mk4/display.rs")]
mod display;
mod keys;
mod leave;
mod lend;
mod memory;
mod noise;
mod pins;
#[cfg_attr(feature = "mk4", path = "mk4/power.rs")]
mod power;
mod reg;
#[cfg(not(feature = "mk4"))]
mod scanner;
mod spi;
mod start;
mod time;
#[cfg(feature = "usb")]
mod usb;
mod watchdog;

pub use boot::{Boot, Pin, WRONG};
pub use card::{Card, CardError, BLOCK};
pub use display::{Display, HEIGHT, WIDTH};
pub use keys::Keys;
pub use leave::{reset, switch_off};
pub use lend::Lend;
pub use memory::{Outer, WORDS};
pub use power::Power;
#[cfg(not(feature = "mk4"))]
pub use scanner::{Reading, Scanner};
pub use time::{Limit, Time};
#[cfg(feature = "usb")]
pub use usb::{Report, Usb, REPORT};
#[cfg(feature = "usb")]
pub use watchdog::Cause;
pub use watchdog::{Mark, Watchdog};

use core::sync::atomic::{AtomicBool, Ordering};

/// Everything there is. The parts are values, and there is one of each.
pub struct Machine {
    pub time: Time,
    pub display: Display,
    pub keys: Keys,
    pub power: Power,
    pub card: Card,
    pub outer: Outer,
    pub boot: Boot,
    #[cfg(feature = "usb")]
    pub usb: Usb,
}

/// What the normal part gets: a watchdog, and no way to the boot program's calls about the PIN and the
/// installation.
pub struct Guarded {
    pub time: Time,
    pub display: Display,
    pub keys: Keys,
    pub power: Power,
    pub card: Card,
    #[cfg(not(feature = "mk4"))]
    pub scanner: Scanner,
    pub watchdog: Watchdog,
    #[cfg(feature = "usb")]
    pub usb: Usb,
}

impl Machine {
    /// Only [`start!`] calls this, once.
    #[doc(hidden)]
    pub fn take() -> Self {
        static TAKEN: AtomicBool = AtomicBool::new(false);
        assert!(!TAKEN.swap(true, Ordering::Relaxed));
        start::settle();
        let time = Time::start();
        start::tick(&time);
        Machine {
            time,
            display: Display::start(time),
            keys: Keys::start(time),
            power: Power::start(),
            card: Card::new(time),
            outer: Outer(()),
            boot: Boot::new(),
            #[cfg(feature = "usb")]
            usb: Usb::start(time),
        }
    }

    /// Starts the watchdog. The boot program must not be asked to install while it runs, so this takes
    /// everything and gives it back without that.
    pub fn guard(self) -> Guarded {
        Guarded {
            watchdog: Watchdog::start(&self.time),
            time: self.time,
            display: self.display,
            keys: self.keys,
            power: self.power,
            card: self.card,
            #[cfg(not(feature = "mk4"))]
            scanner: Scanner::start(self.time),
            #[cfg(feature = "usb")]
            usb: self.usb,
        }
    }
}

impl Guarded {
    /// Random bytes, if the chip's generator passes its tests. Only for hiding what a calculation does
    /// from somebody who measures it: everything must be right without them.
    pub fn noise(&self) -> Option<[u8; 32]> {
        noise::noise(&self.time)
    }
}

/// How far the normal part had come before the last reset.
pub fn mark() -> Mark {
    watchdog::mark()
}

pub fn set_mark(mark: Mark) {
    watchdog::set_mark(mark)
}

/// What started this program.
#[cfg(feature = "usb")]
pub fn cause() -> Cause {
    watchdog::cause()
}

/// The date in the header of the running image.
pub fn own_date() -> [u8; 8] {
    start::own_date()
}

/// Whether the clock of the watchdog runs, and with it maybe the watchdog.
pub fn watchdog_clock_runs() -> bool {
    watchdog::clock_runs()
}

/// Names the function that gets the [`Machine`].
#[macro_export]
macro_rules! start {
    ($main:path) => {
        #[no_mangle]
        extern "C" fn oxivault_start() -> ! {
            let main: fn($crate::Machine) -> ! = $main;
            main($crate::Machine::take())
        }
    };
}
