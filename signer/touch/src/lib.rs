//! The pages of the signer for a touch screen of 480x800 pixels on 52x87 mm, held upright.
//!
//! The program is [`oxivault_signer_screen::run`]. [`Touch`] is what it shows and asks here. The hardware
//! is behind [`Glass`]. There is only one picture, and nothing here keeps a copy of a part of it.
#![no_std]
#![forbid(unsafe_code)]

mod codes;
mod face;
mod finger;
mod paint;
mod passphrase;
mod words;

pub use face::Touch;
pub use finger::Fingers;
pub use paint::{Area, Color, HEIGHT, WIDTH};

use oxivault_signer_screen::Off;

pub enum Event {
    /// What the glass feels, about 60 times a second, whether it has changed or not.
    Fingers(Fingers),
    /// The scanner has read a code.
    Scanned,
    /// The scanner has sent something that is not a whole text.
    Unreadable,
    /// The scanner no longer answers.
    ScannerMissing,
    /// A quarter-second tick.
    Tick,
}

/// The display and the touch controller.
pub trait Glass {
    /// Paints this area, which is never beyond the edge.
    fn fill(&mut self, area: Area, color: Color);

    /// Waits for the next event. Nobody looks at the fingers between two calls.
    fn wait(&mut self) -> Result<Event, Off>;

    /// Elapsed quarters for the idle lock, counted once per tick event.
    fn idle_ticks(&mut self) -> u32 {
        1
    }

    /// A finger has just touched the glass.
    fn touched(&mut self) {}

    /// Gives a QR part its viewing time once it is on the glass.
    fn code_drawn(&mut self) {}
}
