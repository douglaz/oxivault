//! Send only changed pixels to the Q's screen.

use oxivault_signer_q as q;
use oxivault_signer_screen::{Frame, HEIGHT, WIDTH};

/// What the display shows now, so that only new pixels go there. Nothing, before the first screen.
pub struct Shown {
    last: &'static mut Frame,
    whole: bool,
}

impl Shown {
    pub fn new() -> Self {
        static LAST: q::Lend<Frame> = q::Lend::new(Frame::new());
        Shown {
            last: LAST.take(),
            whole: false,
        }
    }

    /// Calls `between` after each row.
    pub fn show(&mut self, display: &mut q::Display, frame: &Frame, mut between: impl FnMut()) {
        for y in 0..HEIGHT {
            let changed = self.last.follow(frame, y);
            let columns = if self.whole { changed } else { 0..WIDTH };
            display.show(y, columns, |x| {
                let [red, green, blue] = frame.pixel(x, y).rgb().map(u16::from);
                red >> 3 << 11 | green >> 2 << 5 | blue >> 3
            });
            between();
        }
        self.whole = true;
    }
}
