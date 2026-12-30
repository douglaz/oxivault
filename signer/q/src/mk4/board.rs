//! Board wiring of the Coldcard Mk4.

use crate::pins::Pin;

pub(crate) const ROWS: [Pin; 4] = [Pin(3, 8), Pin(3, 9), Pin(3, 10), Pin(3, 11)];
pub(crate) const COLUMNS: [Pin; 3] = [Pin(1, 0), Pin(1, 1), Pin(1, 2)];

pub(crate) const CARD_SELECT: Option<Pin> = None;
pub(crate) const CARD_DETECT: Pin = Pin(2, 13);
pub(crate) const CARD_PRESENT_HIGH: bool = true;
