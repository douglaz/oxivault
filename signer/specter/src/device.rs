//! The display, the touch controller, the scanner and the card, for the pages and the program.

use crate::food::Food;
use oxivault_signer_card::file_error;
use oxivault_signer_disco::card::Card;
use oxivault_signer_disco::display::Display;
use oxivault_signer_disco::scanner::{ScanError, Scanner};
use oxivault_signer_disco::{idle, millis, touch};
use oxivault_signer_files::{Fed, Volume};
use oxivault_signer_screen::{Device, File, FileError, Files, Name, Off, elapsed_ticks};
use oxivault_signer_touch::{Area, Color, Event, Fingers, Glass, WIDTH};

/// A QR code has at most so many letters (ISO/IEC 18004, version 40-L, alphanumeric mode).
pub const LONGEST_CODE: usize = 4296;

/// Between two looks at the fingers, in milliseconds.
const LOOK: u32 = 16;
/// The time of a tick.
const TICK: u32 = 250;

pub struct Hardware<'a> {
    display: Display,
    pub touch: Option<touch::Touch>,
    scanner: Option<Scanner>,
    code: &'a mut [u8; LONGEST_CODE],
    length: usize,
    food: &'a Food,
    /// When there was the last look, and the last tick.
    look: u32,
    tick: u32,
    idle: u32,
}

impl<'a> Hardware<'a> {
    pub fn new(display: Display, food: &'a Food, code: &'a mut [u8; LONGEST_CODE]) -> Self {
        let now = millis();
        Hardware {
            display,
            touch: None,
            scanner: None,
            code,
            length: 0,
            food,
            look: 0,
            tick: now,
            idle: now,
        }
    }

    /// Wakes the card up, and finds its files.
    fn open(&self) -> Result<(Fed<Card, impl Fn() + use<'a>>, Volume), FileError> {
        let food = self.food;
        let card = Card::start().map_err(file_error)?;
        let mut card = Fed(card, move || food.earned(1));
        let volume = Volume::open(&mut card).map_err(file_error)?;
        Ok((card, volume))
    }
}

/// The panel scans its rows along the long side, so upright the picture is turned by a quarter.
impl Glass for Hardware<'_> {
    fn fill(&mut self, area: Area, color: Color) {
        let from_right = WIDTH - area.x - area.width;
        let [x, y, width, height] = [area.y, from_right, area.height, area.width].map(|n| n as u32);
        self.display.rect(x, y, width, height, color);
    }

    fn wait(&mut self) -> Result<Event, Off> {
        self.food.refill();
        loop {
            let now = millis();
            if now.wrapping_sub(self.tick) >= TICK {
                self.tick = now;
                return Ok(Event::Tick);
            }
            if now.wrapping_sub(self.look) >= LOOK {
                self.look = now;
                // An answer that got lost says nothing about the fingers.
                if let Some(Ok(fingers)) = self.touch.as_ref().map(touch::Touch::fingers) {
                    return Ok(Event::Fingers(match fingers {
                        touch::Fingers::None => Fingers::None,
                        touch::Fingers::One(x, y) => {
                            Fingers::One(WIDTH - 1 - y as usize, x as usize)
                        }
                        touch::Fingers::More => Fingers::More,
                    }));
                }
            }
            if let Some(scanner) = &mut self.scanner {
                match scanner.poll(self.code) {
                    Ok(None) => {}
                    Ok(Some(length)) => {
                        self.length = length;
                        return Ok(Event::Scanned);
                    }
                    Err(ScanError::Missing) => {
                        self.stop_scanning();
                        return Ok(Event::ScannerMissing);
                    }
                    Err(_) => return Ok(Event::Unreadable),
                }
            }
            idle();
        }
    }

    fn idle_ticks(&mut self) -> u32 {
        elapsed_ticks(&mut self.idle, self.tick, TICK)
    }

    fn touched(&mut self) {
        self.idle = millis();
    }

    fn code_drawn(&mut self) {
        self.tick = millis();
    }
}

impl Device for Hardware<'_> {
    fn scan(&mut self) -> bool {
        self.scanner = Scanner::start().ok();
        self.scanner.is_some()
    }

    fn stop_scanning(&mut self) {
        if let Some(scanner) = self.scanner.take() {
            scanner.stop();
        }
    }

    fn scanned(&self) -> &[u8] {
        &self.code[..self.length]
    }

    fn forget_scan(&mut self) {
        self.code.fill(0);
        core::hint::black_box(&mut *self.code);
        self.length = 0;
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
        if card.0.read_only() {
            return Err(FileError::Locked);
        }
        oxivault_signer_card::save(&mut card, &volume, name, bytes)
    }
}
