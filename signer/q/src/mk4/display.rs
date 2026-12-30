//! The Mk4's 128 × 64 SSD1306. The boot program powers it and brings it up.

use crate::spi::Spi;
use crate::time::Time;

pub const WIDTH: usize = 128;
pub const HEIGHT: usize = 64;

pub struct Display(Spi);

impl Display {
    pub(crate) fn start(time: Time) -> Self {
        // SPI1 runs at most at 120 MHz. Dividing by 16 keeps it within the panel's 10 MHz limit.
        let display = Display(Spi::start(time, 3));
        // Page addressing, start line zero, upright, RAM contents, normal colours, and no scroll.
        display.commands(&[0x20, 2, 0x40, 0xa1, 0xc8, 0xa4, 0xa6, 0x2e]);
        display
    }

    /// Writes one bank of eight rows. Bit 0 is the top pixel of each column in the bank.
    pub fn page(&mut self, bank: usize, columns: &[u8; WIDTH]) {
        assert!(bank < HEIGHT / 8);
        self.commands(&[0xb0 | bank as u8, 0, 0x10]);
        self.0.begin(true);
        for &column in columns {
            self.0.send(column);
        }
        self.0.finish();
    }

    pub(crate) fn dark(&mut self) {
        for bank in 0..HEIGHT / 8 {
            self.page(bank, &[0; WIDTH]);
        }
        self.commands(&[0xae]);
    }

    /// Commands and their parameters both go over SPI with D/C low.
    fn commands(&self, bytes: &[u8]) {
        self.0.begin(false);
        for &byte in bytes {
            self.0.send(byte);
        }
        self.0.finish();
    }
}
