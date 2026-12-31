//! Text and trial pictures for the Mk4's OLED.

use oxivault_signer_q as q;
use oxivault_signer_screen::{oled, Color, Frame, Screen};

pub struct Shown;

impl Shown {
    pub fn new() -> Self {
        Shown
    }

    pub fn show(&mut self, display: &mut q::Display, frame: &Frame, mut between: impl FnMut()) {
        for bank in 0..q::HEIGHT / 8 {
            let columns = core::array::from_fn(|x| {
                let mut bits = 0;
                for y in 0..8 {
                    bits |= u8::from(frame.pixel(x, bank * 8 + y) != Color::Black) << y;
                }
                bits
            });
            display.page(bank, &columns);
            between();
        }
    }

    pub fn page(&mut self, display: &mut q::Display, screen: &Screen<'_>) {
        oled::draw(screen, |bank, columns| display.page(bank, columns));
    }
}
