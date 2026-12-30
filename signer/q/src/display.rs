//! The display: an ST7789 with 320x240 pixels at SPI1. The boot program has set it up. After
//! `catcard-ui`'s `st7789.rs`, cut down.

use crate::pins::{Pin, Pull};
use crate::spi::Spi;
use crate::time::Time;
use core::ops::Range;

pub const WIDTH: usize = 320;
pub const HEIGHT: usize = 240;

const LIGHT: Pin = Pin(4, 3);
/// A second chip can draw on this display. High keeps it off the wires.
const OURS: Pin = Pin(4, 5);
const THEIRS: Pin = Pin(4, 2);

/// The controller's commands (its data sheet, chapter 9): columns, rows, and pixels.
const COLUMNS: u8 = 0x2a;
const ROWS: u8 = 0x2b;
const PIXELS: u8 = 0x2c;

pub struct Display(Spi);

impl Display {
    pub(crate) fn start(time: Time) -> Self {
        THEIRS.input(Pull::Down);
        OURS.open_output(true);
        let mut limit = time.limit(100_000);
        while THEIRS.is_high() && !limit.over() {}
        let spi = Spi::start(time, 0);
        LIGHT.output(true);
        Display(spi)
    }

    /// Fills a part of a row, which takes less than a millisecond. A pixel has 5 bits of red, 6 of green
    /// and 5 of blue.
    pub fn show(&mut self, y: usize, columns: Range<usize>, pixel: impl Fn(usize) -> u16) {
        if columns.is_empty() || columns.end > WIDTH || y >= HEIGHT {
            return;
        }
        self.command(COLUMNS, &range(columns.clone()));
        self.command(ROWS, &range(y..y + 1));
        self.command(PIXELS, &[]);
        self.0.begin(true);
        for x in columns {
            for byte in pixel(x).to_be_bytes() {
                self.0.send(byte);
            }
        }
        self.0.finish();
    }

    /// Forgets the picture, and switches the light off.
    pub(crate) fn dark(&mut self) {
        LIGHT.put(false);
        for y in 0..HEIGHT {
            self.show(y, 0..WIDTH, |_| 0);
        }
    }

    fn command(&mut self, command: u8, data: &[u8]) {
        self.0.begin(false);
        self.0.send(command);
        self.0.finish();
        self.0.begin(true);
        for &byte in data {
            self.0.send(byte);
        }
        self.0.finish();
    }
}

/// From the first to the last.
fn range(range: Range<usize>) -> [u8; 4] {
    let [a, b] = (range.start as u16).to_be_bytes();
    let [c, d] = (range.end as u16 - 1).to_be_bytes();
    [a, b, c, d]
}
