//! The display, the buttons, the camera and the card, for the pages and the program.

use crate::board::{self, Buttons, Camera, Display, card::Card, millis};
use crate::food::Food;
use oxivault_signer_buttons::{SIDE, VIEW};
use oxivault_signer_card::file_error;
use oxivault_signer_files::{Fed, Volume};
use oxivault_signer_screen::{
    Device, Event, File, FileError, Files, Frame, Name, Off, Panel, Press, elapsed_ticks,
};
use oxivault_signer_sight::{self as sight, Sight};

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
    /// What the display shows, so that only what changes has to be sent.
    shown: &'a mut Frame,
    food: &'a Food,
    fingers: Fingers,
    /// While the user scans.
    camera: Option<Camera>,
    /// What the camera saw last.
    sight: &'a mut Sight,
}

struct Fingers {
    buttons: Buttons,
    looked: u32,
    tick: u32,
    idle: u32,
    /// When the button that is held counts again.
    again: u32,
}

impl<'a> Hardware<'a> {
    /// The display is black.
    pub fn new(
        display: Display,
        shown: &'a mut Frame,
        sight: &'a mut Sight,
        food: &'a Food,
    ) -> Self {
        let now = millis();
        Hardware {
            display,
            shown,
            food,
            fingers: Fingers {
                buttons: Buttons::open(),
                looked: 0,
                tick: now,
                idle: now,
                again: 0,
            },
            camera: None,
            sight,
        }
    }

    fn open(&self) -> Result<(Fed<Card, impl Fn() + use<'a>>, Volume), FileError> {
        let food = self.food;
        let card = Card::open().map_err(file_error)?;
        let mut card = Fed(card, move || food.earned(1));
        let volume = Volume::open(&mut card).map_err(file_error)?;
        Ok((card, volume))
    }

    /// The next code in front of the camera, or a button if that comes first. Nothing if neither was in the last
    /// picture.
    fn see(&mut self) -> Option<Event> {
        let (fingers, food) = (&mut self.fingers, self.food);
        let camera = self.camera.as_mut()?;
        let mut event = None;
        let mut go_on = || {
            food.earned(1);
            event = event.or_else(|| fingers.pressed());
            event.is_none()
        };
        let mut found = self.sight.next(&mut go_on);
        if found.is_none() && go_on() {
            let there = camera.take(|| _ = go_on());
            if !there {
                self.stop_scanning();
                return Some(Event::ScannerMissing);
            }
            // The picture is complete, and no other one comes: now it is the panel's turn.
            view(&mut self.display, |x, y| camera.dot(x, y));
            let mut row = |y, dots: &mut [u8]| camera.row(y, BESIDE, dots);
            if self.sight.look(&mut row, &mut go_on) {
                found = self.sight.next(&mut go_on);
            }
        }
        event.or(found.map(|text| match text {
            Ok(()) => Event::Scanned,
            Err(sight::Strange) => Event::Unreadable,
        }))
    }
}

/// The camera's picture is wider than what the reader takes, by so many dots on each side.
const BESIDE: usize = (board::WIDTH - sight::SIDE) / 2;
/// One of so many dots a side goes to the display, which shows all that the reader gets.
const EVERY: usize = sight::SIDE / VIEW[2];
const _: () = assert!(sight::SIDE == board::HEIGHT && EVERY * VIEW[2] == sight::SIDE);

/// Paints the place for the camera's picture. Its left edge is the lower one on the glass.
fn view(display: &mut Display, dot: impl Fn(usize, usize) -> u8) {
    let [left, top, side] = VIEW;
    for y in 0..side {
        let row = |x: usize| {
            let light = dot(BESIDE + (side - 1 - y) * EVERY, (x - left) * EVERY);
            rgb565([light; 3])
        };
        let (from, to) = (left as u16, (left + side) as u16);
        if display.row((top + y) as u16, from, to, row).is_none() {
            board::hang()
        }
    }
}

impl Fingers {
    fn pressed(&mut self) -> Option<Event> {
        let now = millis();
        self.looked = now;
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
fn rgb565(color: [u8; 3]) -> u16 {
    let [red, green, blue] = color.map(u16::from);
    red >> 3 << 11 | green >> 2 << 5 | blue >> 3
}

impl Panel for Hardware<'_> {
    fn show(&mut self, frame: &Frame) {
        for y in 0..SIDE {
            let changed = self.shown.follow(frame, y);
            let (from, to) = (changed.start as u16, changed.end.min(SIDE) as u16);
            if from < to {
                let row = |x| rgb565(frame.pixel(x, y).rgb());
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
        let fingers = &mut self.fingers;
        let now = millis();
        if now.wrapping_sub(fingers.looked) > AWAY {
            fingers.buttons.ignore_held();
            fingers.again = now.wrapping_add(HELD);
        }
        loop {
            let now = millis();
            if now.wrapping_sub(self.fingers.tick) >= TICK {
                self.fingers.tick = now;
                return Ok(Event::Tick);
            }
            if let Some(event) = self.fingers.pressed().or_else(|| self.see()) {
                return Ok(event);
            }
            board::wait(2);
        }
    }

    /// A press during the painting counts, because Previous, Next and Enter do no harm here.
    fn code_drawn(&mut self) {
        self.fingers.looked = millis();
    }

    fn idle_ticks(&mut self) -> u32 {
        elapsed_ticks(&mut self.fingers.idle, self.fingers.tick, TICK)
    }
}

impl Device for Hardware<'_> {
    fn scan(&mut self) -> bool {
        self.camera = Camera::open();
        self.camera.is_some()
    }

    /// The camera is off, and nothing of its pictures stays: neither in the memory nor on the glass.
    fn stop_scanning(&mut self) {
        if self.camera.take().is_some() {
            view(&mut self.display, |_, _| 0);
        }
        self.sight.wipe();
    }

    fn scanned(&self) -> &[u8] {
        self.sight.text()
    }

    fn forget_scan(&mut self) {
        self.sight.wipe();
    }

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
