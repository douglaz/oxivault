//! Board wiring of the Coldcard Q.

use crate::pins::Pin;

pub(crate) const ROWS: [Pin; 6] = [
    Pin(3, 8),
    Pin(3, 9),
    Pin(3, 10),
    Pin(3, 11),
    Pin(3, 12),
    Pin(3, 7),
];
pub(crate) const COLUMNS: [Pin; 10] = [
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
/// Low for the upper slot, high for the lower one.
pub(crate) const CARD_SELECT: Option<Pin> = Some(Pin(2, 13));
pub(crate) const CARD_DETECT: Pin = Pin(3, 3);
pub(crate) const CARD_PRESENT_HIGH: bool = false;
