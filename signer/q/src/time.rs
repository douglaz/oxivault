//! Time, from the counter of the core's clock cycles.

use crate::memory::nothing;
use crate::reg::{
    DEMCR, DWT_CTRL, DWT_CYCCNT, RCC_CCIPR, RCC_CFGR, RCC_CR, RCC_CRRCR, RCC_PLLCFGR,
};

/// The crystal of the board, from which the boot program makes the clock.
const CRYSTAL: u32 = 8;
/// The fastest that this chip can go.
const FASTEST: u32 = 120;

/// Tells the time, and waits.
#[derive(Clone, Copy)]
pub struct Time {
    /// Clock cycles in a microsecond.
    cycles: u32,
}

/// The end of a wait.
pub struct Limit {
    last: u32,
    left: u64,
}

impl Limit {
    /// Whether the time is over. The counter starts again after 35 seconds, so between two calls there
    /// must be less than that.
    pub fn over(&mut self) -> bool {
        let now = DWT_CYCCNT.read();
        self.left = self.left.saturating_sub(now.wrapping_sub(self.last) as u64);
        self.last = now;
        self.left == 0
    }
}

impl Time {
    /// Starts the counter. The speed is what the boot program has set, read from the registers.
    pub(crate) fn start() -> Self {
        DEMCR.set(1 << 24);
        DWT_CTRL.set(1);
        Time { cycles: speed() }
    }

    /// Clock cycles in a microsecond.
    pub fn cycles(&self) -> u32 {
        self.cycles
    }

    /// The free-running cycle counter, wrapping about every 36 seconds at full speed.
    pub fn counter(&self) -> u32 {
        DWT_CYCCNT.read()
    }

    /// Starts the 48 MHz of the card and the USB plug, from an oscillator of their own. Says whether it
    /// runs.
    pub(crate) fn clock_48(&self) -> bool {
        RCC_CRRCR.set(1);
        let runs = RCC_CRRCR.wait(self, 2, 2, 10_000);
        RCC_CCIPR.change(3 << 26, 0);
        runs
    }

    pub fn limit(&self, us: u32) -> Limit {
        Limit {
            last: DWT_CYCCNT.read(),
            left: us as u64 * self.cycles as u64,
        }
    }

    pub fn wait(&self, us: u32) {
        let mut limit = self.limit(us);
        while !limit.over() {
            // There is no hurry to look again, and looking is slow in the emulator.
            for _ in 0..self.cycles.min(8 * us) {
                nothing();
            }
        }
    }
}

/// The clock of the core in MHz (RM0432, chapter "Reset and clock control"). If the registers say
/// something else than a clock from the crystal, the answer is the fastest: then waits are too long,
/// and never too short.
fn speed() -> u32 {
    let (control, config, pll) = (RCC_CR.read(), RCC_CFGR.read(), RCC_PLLCFGR.read());
    let from_pll = config >> 2 & 3 == 3 && pll & 3 == 3 && control >> 17 & 1 == 1;
    let undivided = config >> 7 & 1 == 0;
    if !from_pll || !undivided {
        return FASTEST;
    }
    let (m, n, r) = (
        (pll >> 4 & 15) + 1,
        pll >> 8 & 127,
        2 * ((pll >> 25 & 3) + 1),
    );
    let speed = CRYSTAL * n / (m * r);
    if (1..=FASTEST).contains(&speed) {
        speed
    } else {
        FASTEST
    }
}
