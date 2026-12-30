//! The keyboard: a pressed key joins its row and its column.

use crate::board::{COLUMNS, ROWS};
use crate::pins::Pull;
use crate::time::Time;

/// How long a column takes to follow its row, in microseconds.
const SETTLE: u32 = 10;

pub struct Keys {
    time: Time,
}

impl Keys {
    pub const ROWS: usize = ROWS.len();
    pub const COLUMNS: usize = COLUMNS.len();

    pub(crate) fn start(time: Time) -> Self {
        for column in COLUMNS {
            column.input(Pull::Up);
        }
        for row in ROWS {
            row.open_output(true);
        }
        Keys { time }
    }

    /// The keys that are down at this moment: bit `row * COLUMNS.len() + column` for each.
    pub fn down(&mut self) -> u64 {
        let mut down = 0;
        for (r, row) in ROWS.iter().enumerate() {
            row.put(false);
            self.time.wait(SETTLE);
            for (c, column) in COLUMNS.iter().enumerate() {
                if !column.is_high() {
                    down |= 1 << (COLUMNS.len() * r + c);
                }
            }
            row.put(true);
            self.time.wait(SETTLE);
        }
        down
    }
}
