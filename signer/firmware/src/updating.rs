//! The updater's hardware.

use crate::display::Shown;
use crate::keyboard::{Keyboard, LOOK, TICK};
#[cfg(feature = "trial")]
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_q as q;
use oxivault_signer_screen::{Event, Frame, Off, Panel};
#[cfg(feature = "trial")]
use oxivault_signer_updater::Session;
use oxivault_signer_updater::{Blocks, Bus, CardError, Machine, Outer, Pin, BLOCK};

pub struct Updating {
    time: q::Time,
    display: q::Display,
    keys: q::Keys,
    power: q::Power,
    card: q::Card,
    outer: Outer<Memory>,
    boot: q::Boot,
    keyboard: Keyboard,
    shown: Shown,
    #[cfg(feature = "trial")]
    usb: q::Usb,
}

/// The outer memory has the same two calls on both sides.
struct Memory(q::Outer);

impl Bus for Memory {
    fn store(&mut self, place: usize, word: u32) {
        self.0.store(place, word);
    }
    fn load(&mut self, place: usize) -> u32 {
        self.0.load(place)
    }
    fn pause(&mut self, cycles: u32) {
        self.0.pause(cycles);
    }
}

impl Updating {
    pub fn new(machine: q::Machine, shown: Shown) -> Self {
        Updating {
            time: machine.time,
            display: machine.display,
            keys: machine.keys,
            power: machine.power,
            card: machine.card,
            outer: Outer::new(Memory(machine.outer)),
            boot: machine.boot,
            keyboard: Keyboard::new(),
            shown,
            #[cfg(feature = "trial")]
            usb: machine.usb,
        }
    }

    pub fn end(self) -> (q::Machine, Shown) {
        let machine = q::Machine {
            time: self.time,
            display: self.display,
            keys: self.keys,
            power: self.power,
            card: self.card,
            outer: self.outer.into_bus().0,
            boot: self.boot,
            #[cfg(feature = "trial")]
            usb: self.usb,
        };
        (machine, self.shown)
    }
}

#[cfg(feature = "trial")]
impl Updating {
    /// A computer has sent something: from now on it decides, until the device starts again. It must
    /// not come back from here, because the pages do not know what the memory holds now.
    #[inline(never)]
    fn serve(&mut self, report: &mut q::Report) -> ! {
        /// So long without a word from the computer, in microseconds, and the device starts again.
        const SILENCE: u32 = 120_000_000;
        let mut session = Session::new(crate::MODEL);
        loop {
            let is_pin = report[0] == b'P';
            let answer = session.answer(self, &Secp256k1, report);
            report.fill(0);
            core::hint::black_box(&mut *report);
            if is_pin {
                oxivault_signer_screen::wipe_stack(24);
            }
            if let Some(answer) = answer {
                self.usb.send(&answer);
            }
            let mut limit = self.time.limit(SILENCE);
            loop {
                if self.usb.poll(report) {
                    break;
                }
                if self.power.pressed() {
                    q::switch_off(&mut self.display);
                }
                if limit.over() {
                    q::set_mark(q::Mark::Update);
                    q::reset();
                }
            }
        }
    }
}

impl Panel for Updating {
    fn show(&mut self, frame: &Frame) {
        self.shown.show(&mut self.display, frame, || {});
    }

    #[cfg(feature = "mk4")]
    fn show_screen(&mut self, _: &mut Frame, screen: &oxivault_signer_screen::Screen<'_>) {
        self.shown.page(&mut self.display, screen);
    }

    #[cfg(feature = "mk4")]
    fn menu_key(&self, key: oxivault_signer_screen::Press) -> oxivault_signer_screen::Press {
        crate::keyboard::menu_key(key)
    }

    fn wait(&mut self) -> Result<Event, Off> {
        #[cfg(feature = "trial")]
        let mut report = [0; q::REPORT];
        for _ in 0..TICK {
            #[cfg(feature = "trial")]
            if self.usb.poll(&mut report) {
                self.serve(&mut report);
            }
            self.time.wait(LOOK);
            let event = self.keyboard.look(&mut self.keys, &self.power)?;
            if let Some(event) = event {
                return Ok(event);
            }
        }
        Ok(Event::Tick)
    }
}

impl Blocks for Updating {
    fn block(&mut self, number: u32, bytes: &mut [u8; BLOCK]) -> Result<(), CardError> {
        self.card.read(number, bytes).map_err(card_error)
    }
}

impl Machine for Updating {
    fn card(&mut self) -> Result<(), CardError> {
        self.card.start().map_err(card_error)
    }

    fn store(&mut self, place: u32, words: &[u32]) {
        self.outer.store(place, words);
    }

    fn load(&mut self, place: u32, words: &mut [u32]) {
        self.outer.load(place, words);
    }

    fn pin(&mut self) -> Result<Pin, i32> {
        let q::Pin { left, blank } = self.boot.ask()?;
        Ok(Pin { left, blank })
    }

    fn login(&mut self, pin: &[u8; 32], length: usize) -> Result<bool, i32> {
        match self.boot.login(pin, length) {
            Ok(()) => Ok(true),
            Err(q::WRONG) => Ok(false),
            Err(number) => Err(number),
        }
    }

    fn set_first(&mut self, pin: &[u8; 32], length: usize) -> Result<(), i32> {
        self.boot.set_first(pin, length)
    }

    fn install(&mut self, start: u32, length: u32) -> i32 {
        self.boot.install(start, length)
    }

    fn forget(&mut self) {
        self.boot.forget();
    }
}

pub fn card_error(error: q::CardError) -> CardError {
    match error {
        q::CardError::Missing => CardError::Missing,
        q::CardError::Strange => CardError::Strange,
        q::CardError::Locked => CardError::Locked,
        q::CardError::Broken => CardError::Broken,
    }
}
