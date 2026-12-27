//! The display: an ST7789 with 320x240 pixels at SPI1. The boot program has set it up. After
//! `catcard-ui`'s `st7789.rs`, cut down.

use crate::pins::{Pin, Pull};
use crate::reg::{RCC_APB2ENR, SPI_CR1, SPI_CR2, SPI_DR, SPI_SR};
use crate::time::Time;
use core::ops::Range;

pub const WIDTH: usize = 320;
pub const HEIGHT: usize = 240;

const CHOSEN: Pin = Pin(0, 4);
const CLOCK: Pin = Pin(0, 5);
const DATA: Pin = Pin(0, 7);
/// Low for a command, high for its data.
const IS_DATA: Pin = Pin(0, 8);
const LIGHT: Pin = Pin(4, 3);
/// A second chip can draw on this display. High keeps it off the wires.
const OURS: Pin = Pin(4, 5);
const THEIRS: Pin = Pin(4, 2);

/// The controller's commands (its data sheet, chapter 9): columns, rows, and pixels.
const COLUMNS: u8 = 0x2a;
const ROWS: u8 = 0x2b;
const PIXELS: u8 = 0x2c;

const ROOM: u32 = 1 << 1;
/// The bits for bytes that wait, and for one that is on its way.
const BUSY: u32 = 3 << 11 | 1 << 7;
/// Far longer than a byte takes.
const PATIENCE: u32 = 1000;

pub struct Display {
    time: Time,
}

impl Display {
    pub(crate) fn start(time: Time) -> Self {
        THEIRS.input(Pull::Down);
        OURS.open_output(true);
        let mut limit = time.limit(100_000);
        while THEIRS.is_high() && !limit.over() {}
        CHOSEN.output(true);
        IS_DATA.output(true);
        CLOCK.function(5, Pull::None);
        DATA.function(5, Pull::None);
        RCC_APB2ENR.set(1 << 12);
        RCC_APB2ENR.read();
        SPI_CR1.write(0);
        // Eight bits at a time, and master with half the speed of the bus.
        SPI_CR2.write(7 << 8 | 1 << 12);
        SPI_CR1.write(1 << 9 | 1 << 8 | 1 << 2);
        SPI_CR1.set(1 << 6);
        LIGHT.output(true);
        Display { time }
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
        CHOSEN.put(false);
        for x in columns {
            for byte in pixel(x).to_be_bytes() {
                self.send(byte);
            }
        }
        self.finish();
    }

    /// Forgets the picture, and switches the light off.
    pub(crate) fn dark(&mut self) {
        LIGHT.put(false);
        for y in 0..HEIGHT {
            self.show(y, 0..WIDTH, |_| 0);
        }
    }

    fn command(&mut self, command: u8, data: &[u8]) {
        IS_DATA.put(false);
        CHOSEN.put(false);
        self.send(command);
        self.finish();
        IS_DATA.put(true);
        CHOSEN.put(false);
        for &byte in data {
            self.send(byte);
        }
        self.finish();
    }

    fn send(&mut self, byte: u8) {
        SPI_SR.wait(&self.time, ROOM, ROOM, PATIENCE);
        SPI_DR.write_byte(byte);
    }

    /// Waits until the last byte is out.
    fn finish(&mut self) {
        SPI_SR.wait(&self.time, BUSY, 0, PATIENCE);
        CHOSEN.put(true);
    }
}

/// From the first to the last.
fn range(range: Range<usize>) -> [u8; 4] {
    let [a, b] = (range.start as u16).to_be_bytes();
    let [c, d] = (range.end as u16 - 1).to_be_bytes();
    [a, b, c, d]
}
