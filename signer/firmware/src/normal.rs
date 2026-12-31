//! The normal part: the signer, or in the trial image the tests of the hardware. It has a watchdog, and no
//! way to install anything.

use crate::display::Shown;
use crate::keyboard::{Keyboard, LOOK};
use core::cell::Cell;
use oxivault_signer_q as q;
use oxivault_signer_screen::{elapsed_ticks, End, Event, Frame, Off, Panel};

pub struct Normal<'a> {
    pub machine: q::Guarded,
    pub keyboard: Keyboard,
    shown: Shown,
    pub food: &'a Food,
    /// Cycle counter at the last tick or key press.
    tick: u32,
    /// Cycle counter through the last quarter counted toward the idle lock.
    idle: u32,
}

/// A key, a scanner event or a new frame refills the watchdog budget. This limits work
/// between events, but a loop that keeps drawing frames can keep the watchdog fed.
pub struct Food {
    watchdog: q::Watchdog,
    left: Cell<u32>,
}

/// Between two looks at the scanner, in microseconds.
#[cfg(not(feature = "mk4"))]
const PAUSE: u32 = 200;
/// A quarter of a second, in microseconds.
const TICK: u32 = 250_000;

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
        #[cfg(not(feature = "mk4"))]
        {
            let q::Guarded {
                display, scanner, ..
            } = &mut self.machine;
            self.shown.show(display, frame, || scanner.listen());
        }
        #[cfg(feature = "mk4")]
        self.shown.show(&mut self.machine.display, frame, || {});
        self.food.refill();
    }

    #[cfg(feature = "mk4")]
    fn show_screen(&mut self, _: &mut Frame, screen: &oxivault_signer_screen::Screen<'_>) {
        self.shown.page(&mut self.machine.display, screen);
        self.food.refill();
    }

    #[cfg(feature = "mk4")]
    fn menu_key(&self, key: oxivault_signer_screen::Press) -> oxivault_signer_screen::Press {
        crate::keyboard::menu_key(key)
    }

    fn wait(&mut self) -> Result<Event, Off> {
        let quarter = self.machine.time.cycles() * TICK;
        loop {
            self.food.earned(0);
            #[cfg(feature = "trial")]
            self.listen();
            let machine = &mut self.machine;
            #[cfg(not(feature = "mk4"))]
            {
                let mut pause = machine.time.limit(LOOK);
                while !pause.over() {
                    machine.scanner.listen();
                    machine.time.wait(PAUSE);
                }
            }
            #[cfg(feature = "mk4")]
            machine.time.wait(LOOK);
            let event = self.keyboard.look(&mut machine.keys, &machine.power)?;
            let now = machine.time.counter();
            let tick_due = now.wrapping_sub(self.tick) >= quarter;
            // Keys and elapsed time both take precedence over scanner traffic.
            #[cfg(not(feature = "mk4"))]
            let event = event.or_else(|| {
                if tick_due {
                    return None;
                }
                machine.scanner.reading().map(|reading| match reading {
                    q::Reading::Text => Event::Scanned,
                    q::Reading::Unreadable => Event::Unreadable,
                })
            });
            if let Some(event) = event {
                if matches!(event, Event::Key(_)) {
                    self.tick = now;
                    self.idle = now;
                }
                self.food.refill();
                return Ok(event);
            }
            if tick_due {
                self.tick = now;
                return Ok(Event::Tick);
            }
        }
    }

    fn idle_ticks(&mut self) -> u32 {
        elapsed_ticks(&mut self.idle, self.tick, self.machine.time.cycles() * TICK)
    }

    fn code_drawn(&mut self) {
        self.tick = self.machine.time.counter();
    }
}

/// Starts the device again, in the updater.
pub fn update() -> ! {
    q::set_mark(q::Mark::Update);
    q::reset()
}

pub fn run(machine: q::Guarded, frame: &mut Frame, shown: Shown) -> ! {
    let food = Food::new(machine.watchdog);
    let tick = machine.time.counter();
    let mut normal = Normal {
        machine,
        keyboard: Keyboard::new(),
        shown,
        food: &food,
        tick,
        idle: tick,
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
