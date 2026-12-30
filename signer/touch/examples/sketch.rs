//! Draws pages of the signer on this machine: `sketch CARD OUT WORD...`. Each word is a button to touch,
//! which is found by its letters in the picture, `=NAME` saves the picture, `~` lets a quarter of a second
//! go by, and `+TEXT` holds a code before the scanner. `_` in a word is a space.

use oxivault_signer_core::{Joiner, Signature, WalletKey, MAX_INPUTS, MAX_OUTPUTS};
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_screen::{
    run, Device, File, FileError, Files, Memory, Name, Off, Painter, Unpacker, BODY, LARGEST,
    TITLE, WALLET_FILE,
};
use oxivault_signer_touch::{Area, Color, Event, Fingers, Glass, Touch, HEIGHT, WIDTH};
use std::collections::VecDeque;
use std::fs;
use std::path::PathBuf;

struct Table {
    card: PathBuf,
    out: PathBuf,
    pixels: Vec<Color>,
    words: VecDeque<String>,
    events: VecDeque<Fingers>,
    names: Vec<String>,
    scanned: Vec<u8>,
}

impl Table {
    /// Where these letters are, on a ground of one colour. The letters of keys stand alone.
    fn find(&self, label: &[u8]) -> Option<(usize, usize)> {
        // So many pixels at both sides of a label are empty, and more beside the letter of a key.
        let beside = if label.len() == 1 { 22 } else { 7 };
        let sizes = [(&TITLE, 2, 22), (&BODY, 1, BODY.step)];
        sizes.into_iter().find_map(|(font, scale, step)| {
            let ink = |x: usize, y: usize| {
                let letter = label[(x / step).min(label.len() - 1)];
                let right = (x - (x / step).min(label.len() - 1) * step) / scale;
                right < font.step && font.ink(letter, right, y / scale)
            };
            let (width, height) = (label.len() * step, font.height * scale);
            let fits = |left: usize, top: usize| {
                let at = |x, y| self.pixels[(top + y) * WIDTH + left + x];
                let paper = at(0, 0);
                // Nothing else is beside it, or this is a part of a longer label.
                let empty = |x: usize| (0..height).all(|y| at(x, y) == paper);
                if left < beside || !(1..=beside).all(|i| empty(width - 1 + i)) {
                    return false;
                }
                let before =
                    |i| (0..height).all(|y| self.pixels[(top + y) * WIDTH + left - i] == paper);
                let points = || (0..height).flat_map(|y| (0..width).map(move |x| (x, y)));
                let color = points().find(|(x, y)| ink(*x, *y)).map(|(x, y)| at(x, y));
                (1..=beside).all(before)
                    && color != Some(paper)
                    && points()
                        .all(|(x, y)| Some(at(x, y)) == if ink(x, y) { color } else { Some(paper) })
            };
            let tops = (56..HEIGHT - height).rev();
            tops.flat_map(|y| (0..WIDTH - width - beside).map(move |x| (x, y)))
                .find(|(x, y)| fits(*x, *y))
                .map(|(x, y)| (x + width / 2, y + height / 2))
        })
    }
}

impl Glass for Table {
    fn fill(&mut self, area: Area, color: Color) {
        for y in area.y..area.y + area.height {
            self.pixels[y * WIDTH + area.x..][..area.width].fill(color);
        }
    }

    fn wait(&mut self) -> Result<Event, Off> {
        loop {
            if let Some(fingers) = self.events.pop_front() {
                return Ok(Event::Fingers(fingers));
            }
            let word = self.words.pop_front().ok_or(Off)?;
            if word == "~" {
                return Ok(Event::Tick);
            } else if let Some(text) = word.strip_prefix('+') {
                self.scanned = text.as_bytes().to_vec();
                return Ok(Event::Scanned);
            } else if let Some(name) = word.strip_prefix('=') {
                let mut file = format!("P6\n{WIDTH} {HEIGHT}\n255\n").into_bytes();
                for color in &self.pixels {
                    let (r, g, b) = (color >> 11, color >> 5 & 63, color & 31);
                    file.extend([
                        (r * 255 / 31) as u8,
                        (g * 255 / 63) as u8,
                        (b * 255 / 31) as u8,
                    ]);
                }
                fs::write(self.out.join(format!("{name}.ppm")), file).unwrap();
            } else {
                let label = word.replace('_', " ");
                let (x, y) = self
                    .find(label.as_bytes())
                    .unwrap_or_else(|| panic!("no {label}"));
                let (up, down) = (Fingers::None, Fingers::One(x, y));
                self.events.extend([up, up, down, down, up, up]);
            }
        }
    }
}

impl Device for Table {
    fn scan(&mut self) -> bool {
        true
    }
    fn stop_scanning(&mut self) {}
    fn scanned(&self) -> &[u8] {
        &self.scanned
    }

    fn forget_scan(&mut self) {
        self.scanned.fill(0);
        std::hint::black_box(&mut self.scanned);
        self.scanned.clear();
    }
    fn list(&mut self, files: &mut Files) -> Result<(), FileError> {
        files.clear();
        self.names.clear();
        for entry in fs::read_dir(&self.card).map_err(|_| FileError::Missing)? {
            let name = entry.unwrap().file_name().into_string().unwrap();
            if let Some(shown) = files.name(name.chars()) {
                files.add(File {
                    name: shown,
                    place: self.names.len() as u32,
                });
                self.names.push(name);
            }
        }
        Ok(())
    }
    fn read(&mut self, file: &File, memory: &mut [u8]) -> Result<usize, FileError> {
        let bytes = fs::read(self.card.join(&self.names[file.place as usize])).unwrap();
        memory
            .get_mut(..bytes.len())
            .ok_or(FileError::TooLarge)?
            .copy_from_slice(&bytes);
        Ok(bytes.len())
    }
    fn save(&mut self, name: &Name, bytes: &[u8]) -> Result<(), FileError> {
        let name = std::str::from_utf8(name.as_bytes()).unwrap();
        fs::write(self.out.join(name), bytes).map_err(|_| FileError::Broken)
    }
}

fn main() {
    let mut words = std::env::args().skip(1);
    let mut table = Table {
        card: words.next().unwrap().into(),
        out: words.next().unwrap().into(),
        pixels: vec![0; WIDTH * HEIGHT],
        words: words.collect(),
        events: VecDeque::new(),
        names: vec![],
        scanned: vec![],
    };
    let mut painter = Painter::new();
    painter.hurry();
    let memory = Memory {
        file: &mut [0; LARGEST],
        wallet_file: &mut [0; WALLET_FILE],
        joiner: &mut Box::new(Joiner::new()),
        painter: &mut painter,
        files: &mut Files::new(),
        unpacker: &mut Unpacker::new(),
        keys: &mut [WalletKey::EMPTY; MAX_INPUTS + MAX_OUTPUTS],
        signatures: &mut [Signature::EMPTY; MAX_INPUTS],
        stack: 24,
    };
    let end = run(&Secp256k1, &mut Touch::new(&mut table), memory);
    println!("{end:?}");
}
