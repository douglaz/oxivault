//! Locks a device that nobody uses.

use crate::{Event, Frame, Off, Panel, Press, Screen};

/// Five minutes, in quarters of a second.
pub const LONGEST: u32 = 5 * 60 * 4;

/// Counts elapsed quarters and retains any fraction for the next call.
/// The period is nonzero, and the counter must not make a full turn between calls.
pub fn elapsed_ticks(since: &mut u32, now: u32, quarter: u32) -> u32 {
    let elapsed = now.wrapping_sub(*since) / quarter;
    *since = since.wrapping_add(elapsed * quarter);
    elapsed
}

/// The device, until there was no key for five minutes. Then it answers as if it were switched off, so
/// that everything on the way back is wiped.
pub struct Quiet<'a, D> {
    device: &'a mut D,
    /// How long it is since the last key.
    ticks: u32,
}

impl<'a, D> Quiet<'a, D> {
    pub fn new(device: &'a mut D) -> Self {
        Quiet { device, ticks: 0 }
    }

    pub fn device(&mut self) -> &mut D {
        self.device
    }

    /// Whether this was the reason for the last [`Off`]. After that, the time starts again.
    pub fn was_quiet(&mut self) -> bool {
        core::mem::take(&mut self.ticks) >= LONGEST
    }
}

impl<D: Panel> Panel for Quiet<'_, D> {
    fn show(&mut self, frame: &Frame) {
        self.device.show(frame);
    }

    fn show_screen(&mut self, frame: &mut Frame, screen: &Screen<'_>) {
        self.device.show_screen(frame, screen);
    }

    fn menu_key(&self, key: Press) -> Press {
        self.device.menu_key(key)
    }

    fn wait(&mut self) -> Result<Event, Off> {
        let event = self.device.wait().inspect_err(|Off| self.ticks = 0)?;
        match event {
            Event::Key(_) => self.ticks = 0,
            Event::Tick => self.ticks += self.device.idle_ticks(),
            Event::Repeat(_) | Event::Scanned | Event::Unreadable | Event::ScannerMissing => {}
        }
        if self.ticks >= LONGEST {
            return Err(Off);
        }
        Ok(event)
    }
}
