//! The keyboard: 60 places in 6 rows and 10 columns. A pressed key joins its row and its column.

use crate::pins::{Pin, Pull};
use crate::time::Time;

const ROWS: [Pin; 6] = [
    Pin(3, 8),
    Pin(3, 9),
    Pin(3, 10),
    Pin(3, 11),
    Pin(3, 12),
    Pin(3, 7),
];
const COLUMNS: [Pin; 10] = [
    Pin(1, 0),
    Pin(1, 1),
    Pin(1, 2),
    Pin(1, 5),
    Pin(1, 8),
    Pin(1, 9),
    Pin(1, 10),
    Pin(3, 13),
    Pin(3, 14),
    Pin(3, 15),
];
/// How long a column takes to follow its row, in microseconds.
const SETTLE: u32 = 10;

pub struct Keys {
    time: Time,
}

impl Keys {
    pub(crate) fn start(time: Time) -> Self {
        for column in COLUMNS {
            column.input(Pull::Up);
        }
        for row in ROWS {
            row.open_output(true);
        }
        Keys { time }
    }

    /// The keys that are down at this moment: bit 10 * row + column for each.
    pub fn down(&mut self) -> u64 {
        let mut down = 0;
        for (r, row) in ROWS.iter().enumerate() {
            row.put(false);
            self.time.wait(SETTLE);
            for (c, column) in COLUMNS.iter().enumerate() {
                if !column.is_high() {
                    down |= 1 << (10 * r + c);
                }
            }
            row.put(true);
            self.time.wait(SETTLE);
        }
        down
    }
}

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
