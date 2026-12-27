//! The normal part: the signer, or in the trial image the tests of the hardware. It has a watchdog, and no
//! way to install anything.

use crate::keyboard::{Keyboard, LOOK, TICK};
use crate::updating::Shown;
use core::cell::Cell;
use oxivault_signer_q as q;
use oxivault_signer_screen::{End, Event, Frame, Off, Panel};

pub struct Normal<'a> {
    pub machine: q::Guarded,
    pub keyboard: Keyboard,
    shown: Shown,
    pub food: &'a Food,
    /// How often this has looked at the keys since the last tick.
    looks: u32,
}

/// What the watchdog gets while nobody looks at the keys: something for each piece of work that was done,
/// but only so much until the user presses the next key. A program that goes round in circles runs out of
/// it, even if it does work.
pub struct Food {
    watchdog: q::Watchdog,
    left: Cell<u32>,
}

/// Between two looks at the scanner, in microseconds.
const PAUSE: u32 = 200;

/// Enough for the longest work between two keys: checking and signing a file with 64 inputs, and looking
/// through the tables of a large card.
const PORTIONS: u32 = 400_000;

impl Food {
    pub fn new(watchdog: q::Watchdog) -> Self {
        Food {
            watchdog,
            // Nothing before the first screen.
            left: Cell::new(0),
        }
    }

    /// Some work was done, which is worth so many portions.
    pub fn earned(&self, portions: u32) {
        if let Some(left) = self.left.get().checked_sub(portions) {
            self.left.set(left);
            self.watchdog.feed();
        }
    }

    fn refill(&self) {
        self.left.set(PORTIONS);
    }
}

impl Panel for Normal<'_> {
    fn show(&mut self, frame: &Frame) {
        let q::Guarded {
            display, scanner, ..
        } = &mut self.machine;
        self.shown.show(display, frame, || scanner.listen());
        self.food.refill();
    }

    fn wait(&mut self) -> Result<Event, Off> {
        loop {
            self.food.earned(0);
            #[cfg(feature = "trial")]
            self.listen();
            let machine = &mut self.machine;
            let mut pause = machine.time.limit(LOOK);
            while !pause.over() {
                machine.scanner.listen();
                machine.time.wait(PAUSE);
            }
            let pressed = self.keyboard.look(&mut machine.keys, &machine.power)?;
            self.looks += 1;
            // A key first: nobody shall wait for a scanner that never stops.
            let read = || {
                machine.scanner.reading().map(|reading| match reading {
                    q::Reading::Text => Event::Scanned,
                    q::Reading::Unreadable => Event::Unreadable,
                })
            };
            if let Some(event) = pressed.or_else(read) {
                self.food.refill();
                return Ok(event);
            }
            if self.looks >= TICK {
                self.looks = 0;
                return Ok(Event::Tick);
            }
        }
    }
}

/// Starts the device again, in the updater.
pub fn update() -> ! {
    q::set_mark(q::Mark::Update);
    q::reset()
}

pub fn run(machine: q::Guarded, frame: &mut Frame, shown: Shown) -> ! {
    let food = Food::new(machine.watchdog);
    let mut normal = Normal {
        machine,
        keyboard: Keyboard::new(),
        shown,
        food: &food,
        looks: 0,
    };
    #[cfg(broken)]
    {
        food.refill();
        crate::broken::fail(&mut normal.machine, &food);
    }
    #[cfg(feature = "trial")]
    let end = crate::trial::run(&mut normal, frame);
    #[cfg(not(feature = "trial"))]
    let end = crate::signer::run(&mut normal, frame);
    if end == End::Update {
        update();
    }
    q::set_mark(q::Mark::None);
    q::switch_off(&mut normal.machine.display)
}
