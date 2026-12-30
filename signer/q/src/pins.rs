//! The pins of the board that this crate uses. Which pin is what: `hw-reference` as cited by CatCard's
//! `catcard-board`, and wltemu's model of the board.

use crate::reg::{port, Port, RCC_AHB2ENR};

/// A pin: its port, 0 for A, and its number.
#[derive(Clone, Copy)]
pub(crate) struct Pin(pub(crate) usize, pub(crate) usize);

#[derive(Clone, Copy)]
pub(crate) enum Pull {
    None = 0,
    Up = 1,
    #[cfg(not(feature = "mk4"))]
    Down = 2,
}

impl Pin {
    pub(crate) fn is_high(self) -> bool {
        port(self.0, Port::Input).read() >> self.1 & 1 == 1
    }

    pub(crate) fn put(self, high: bool) {
        // The lower half of the register sets pins, the upper half clears them.
        let bit = if high { self.1 } else { self.1 + 16 };
        port(self.0, Port::Set).write(1 << bit);
    }

    pub(crate) fn input(self, pull: Pull) {
        self.clock();
        self.field(Port::Pull, pull as u32);
        self.field(Port::Mode, 0);
    }

    pub(crate) fn output(self, high: bool) {
        self.clock();
        self.put(high);
        self.open(false);
        self.field(Port::Pull, Pull::None as u32);
        self.field(Port::Mode, 1);
    }

    /// An output that only pulls down. A resistor pulls up.
    pub(crate) fn open_output(self, high: bool) {
        self.clock();
        self.put(high);
        self.open(true);
        self.field(Port::Pull, Pull::Up as u32);
        self.field(Port::Mode, 1);
    }

    /// Gives the pin to a part of the chip.
    pub(crate) fn function(self, number: u32, pull: Pull) {
        self.clock();
        let register = if self.1 < 8 {
            Port::LowFunctions
        } else {
            Port::HighFunctions
        };
        let shift = 4 * (self.1 % 8);
        port(self.0, register).change(15 << shift, number << shift);
        self.open(false);
        self.field(Port::Pull, pull as u32);
        self.field(Port::Speed, 3);
        self.field(Port::Mode, 2);
    }

    /// Without its clock, a port ignores everything.
    fn clock(self) {
        RCC_AHB2ENR.set(1 << self.0);
        // The clock takes two cycles to arrive.
        RCC_AHB2ENR.read();
    }

    fn open(self, open: bool) {
        port(self.0, Port::Type).change(1 << self.1, (open as u32) << self.1);
    }

    fn field(self, register: Port, value: u32) {
        let shift = 2 * self.1;
        port(self.0, register).change(3 << shift, value << shift);
    }
}
