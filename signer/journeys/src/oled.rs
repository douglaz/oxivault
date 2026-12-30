//! Reads the Mk4 display captured by the emulator.

use oxivault_signer_screen::oled::{HEIGHT, WIDTH};
use oxivault_signer_simulator::{read_oled, Seen};
use wltemu::wallet::Frame;

pub fn read(frame: Frame<'_>) -> Option<Seen> {
    if usize::from(frame.width) != WIDTH || usize::from(frame.height) != HEIGHT {
        return None;
    }
    read_oled(|x, y| frame.rgba[(WIDTH * y + x) * 4] >= 128)
}
