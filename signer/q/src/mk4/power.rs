//! The Mk4 runs while its USB cable supplies power.

use crate::{Time, Watchdog};

pub struct Power;

impl Power {
    pub(crate) fn start() -> Self {
        Power
    }

    /// The Mk4 has no power button.
    pub fn pressed(&self) -> bool {
        false
    }
}

/// Wait for the cable to be pulled, with the screen dark and memory wiped.
pub(crate) extern "C" fn stay_off() -> ! {
    let time = Time::start();
    loop {
        Watchdog::feed_if_running();
        time.wait(20_000);
    }
}
