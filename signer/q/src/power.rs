//! The Q's batteries, power button and way back from a dark display.

use crate::boot;
use crate::leave::restart;
use crate::noise;
use crate::pins::{Pin, Pull};
use crate::time::Time;
use crate::watchdog::Watchdog;

/// Where the power comes from.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Source {
    Batteries,
    /// Through the cable.
    Outside,
}

/// The power button, which only joins a wire to the ground: this program must do the rest. And what the
/// board says about the source of the power.
pub struct Power {
    /// Low on batteries.
    outside: Pin,
}

impl Power {
    const BUTTON: Pin = Pin(1, 12);
    /// Joined to the ground on boards from revision D on. They have the signal at the first of these
    /// pins, and the older ones at the second.
    const NEWER: Pin = Pin(2, 3);
    const OUTSIDE: [Pin; 2] = [Pin(4, 7), Pin(2, 1)];

    pub(crate) fn start() -> Self {
        Self::BUTTON.input(Pull::Up);
        Self::NEWER.input(Pull::Up);
        let older = Self::NEWER.is_high();
        let outside = Self::OUTSIDE[older as usize];
        outside.input(Pull::None);
        Power { outside }
    }

    pub fn pressed(&self) -> bool {
        !Self::BUTTON.is_high()
    }

    pub fn source(&self) -> Source {
        if self.outside.is_high() {
            Source::Outside
        } else {
            Source::Batteries
        }
    }
}

pub(crate) extern "C" fn stay_off() -> ! {
    /// How often this looks, in microseconds.
    const LOOK: u32 = 20_000;
    let time = Time::start();
    let power = Power::start();
    // The button that has switched the device off may still be down.
    let mut let_go = false;
    loop {
        if power.source() == Source::Batteries {
            // Whatever ran before, the updater too, which has no watchdog.
            noise::start(&time);
            Watchdog::start(&time);
            boot::power_off();
        }
        Watchdog::feed_if_running();
        time.wait(LOOK);
        if !power.pressed() {
            let_go = true;
        } else if let_go {
            restart();
        }
    }
}
