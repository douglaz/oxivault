//! The display, the buttons and the card, for the pages and the program.

use crate::board::{self, Buttons, Display, card::Card, millis};
use crate::food::Food;
use oxivault_signer_buttons::SIDE;
use oxivault_signer_card::file_error;
use oxivault_signer_files::{Fed, Volume};
use oxivault_signer_screen::{
    Color, Device, Event, File, FileError, Files, Frame, Name, Off, Panel, Press, elapsed_ticks,
};

/// The time of a tick, in milliseconds.
const TICK: u32 = 250;
/// Previous or Next that is held for so long repeats, and then every so often.
const HELD: u32 = 600;
const AGAIN: u32 = 120;
/// If the program was away for so long, the user has seen another page before.
const AWAY: u32 = 60;

const ENTER: u32 = 1;
const NEXT: u32 = 2;
const PREVIOUS: u32 = 4;

pub struct Hardware<'a> {
    display: Display,
    buttons: Buttons,
    /// What the display shows, so that only what changes has to be sent.
    shown: &'a mut Frame,
    food: &'a Food,
    looked: u32,
    tick: u32,
    idle: u32,
    /// When the button that is held counts again.
    again: u32,
}

impl<'a> Hardware<'a> {
    /// The display is black.
    pub fn new(display: Display, shown: &'a mut Frame, food: &'a Food) -> Self {
        let now = millis();
        Hardware {
            display,
            buttons: Buttons::open(),
            shown,
            food,
            looked: 0,
            tick: now,
            idle: now,
            again: 0,
        }
    }

    fn open(&self) -> Result<(Fed<Card, impl Fn() + use<'a>>, Volume), FileError> {
        let food = self.food;
        let card = Card::open().map_err(file_error)?;
        let mut card = Fed(card, move || food.earned(1));
        let volume = Volume::open(&mut card).map_err(file_error)?;
        Ok((card, volume))
    }

    fn pressed(&mut self, now: u32) -> Option<Event> {
        let mut button = self.buttons.pressed();
        let held = self.buttons.held();
        let repeat = button == 0;
        if !repeat {
            self.again = now.wrapping_add(HELD);
        } else if held & (NEXT | PREVIOUS) != 0 && now.wrapping_sub(self.again) as i32 >= 0 {
            button = held;
            self.again = now.wrapping_add(AGAIN);
        }
        // Two buttons at once are no press.
        let press = match button {
            _ if button != held => return None,
            ENTER => Press::Enter,
            NEXT => Press::Down,
            PREVIOUS => Press::Up,
            _ => return None,
        };
        if repeat {
            Some(Event::Repeat(press))
        } else {
            self.tick = now;
            self.idle = now;
            Some(Event::Key(press))
        }
    }
}

/// RGB565.
fn rgb565(color: Color) -> u16 {
    let [red, green, blue] = color.rgb().map(u16::from);
    red >> 3 << 11 | green >> 2 << 5 | blue >> 3
}

impl Panel for Hardware<'_> {
    fn show(&mut self, frame: &Frame) {
        for y in 0..SIDE {
            let changed = self.shown.follow(frame, y);
            let (from, to) = (changed.start as u16, changed.end.min(SIDE) as u16);
            if from < to {
                let row = |x| rgb565(frame.pixel(x, y));
                if self.display.row(y as u16, from, to, row).is_none() {
                    // The watchdog starts everything again.
                    board::hang()
                }
            }
        }
        // While this page is there, the memory itself has nothing that was wiped before it.
        board::write_back_used(crate::STACK);
    }

    fn wait(&mut self) -> Result<Event, Off> {
        self.food.refill();
        let now = millis();
        if now.wrapping_sub(self.looked) > AWAY {
            self.buttons.ignore_held();
            self.again = now.wrapping_add(HELD);
        }
        loop {
            let now = millis();
            self.looked = now;
            if now.wrapping_sub(self.tick) >= TICK {
                self.tick = now;
                return Ok(Event::Tick);
            }
            if let Some(event) = self.pressed(now) {
                return Ok(event);
            }
            board::wait(2);
        }
    }

    fn idle_ticks(&mut self) -> u32 {
        elapsed_ticks(&mut self.idle, self.tick, TICK)
    }
}

/// There is no scanner.
impl Device for Hardware<'_> {
    fn scan(&mut self) -> bool {
        false
    }

    fn stop_scanning(&mut self) {}

    fn scanned(&self) -> &[u8] {
        &[]
    }

    fn forget_scan(&mut self) {}

    fn list(&mut self, files: &mut Files) -> Result<(), FileError> {
        let (mut card, volume) = self.open()?;
        oxivault_signer_card::list(&mut card, &volume, files)
    }

    fn read(&mut self, file: &File, memory: &mut [u8]) -> Result<usize, FileError> {
        let (mut card, volume) = self.open()?;
        oxivault_signer_card::read(&mut card, &volume, file, memory)
    }

    fn save(&mut self, name: &Name, bytes: &[u8]) -> Result<(), FileError> {
        let (mut card, volume) = self.open()?;
        oxivault_signer_card::save(&mut card, &volume, name, bytes)
    }
}
