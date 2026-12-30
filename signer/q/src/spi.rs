//! The display bus shared by the Q and Mk4.

use crate::pins::{Pin, Pull};
use crate::reg::{RCC_APB2ENR, SPI_CR1, SPI_CR2, SPI_DR, SPI_SR};
use crate::time::Time;

const CHOSEN: Pin = Pin(0, 4);
const CLOCK: Pin = Pin(0, 5);
const DATA: Pin = Pin(0, 7);
const IS_DATA: Pin = Pin(0, 8);

const ROOM: u32 = 1 << 1;
/// The bits for bytes that wait, and for one that is on its way.
const BUSY: u32 = 3 << 11 | 1 << 7;
const PATIENCE: u32 = 1000;

pub(crate) struct Spi(Time);

impl Spi {
    pub(crate) fn start(time: Time, divisor_bits: u32) -> Self {
        CHOSEN.output(true);
        IS_DATA.output(true);
        CLOCK.function(5, Pull::None);
        DATA.function(5, Pull::None);
        RCC_APB2ENR.set(1 << 12);
        RCC_APB2ENR.read();
        SPI_CR1.write(0);
        // Eight bits at a time, as master, with software slave selection.
        SPI_CR2.write(7 << 8 | 1 << 12);
        SPI_CR1.write(1 << 9 | 1 << 8 | divisor_bits << 3 | 1 << 2);
        SPI_CR1.set(1 << 6);
        Spi(time)
    }

    pub(crate) fn begin(&self, data: bool) {
        IS_DATA.put(data);
        CHOSEN.put(false);
    }

    pub(crate) fn send(&self, byte: u8) {
        SPI_SR.wait(&self.0, ROOM, ROOM, PATIENCE);
        SPI_DR.write_byte(byte);
    }

    pub(crate) fn finish(&self) {
        SPI_SR.wait(&self.0, BUSY, 0, PATIENCE);
        CHOSEN.put(true);
    }
}
