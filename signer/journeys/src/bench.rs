//! An emulated Coldcard on the bench: its keys, its screen, its card, its power and its flash.

use crate::common::WORDS;
use crate::factory::PIN;
use crate::reader::Reader;
use oxivault_signer_core::{sha256, Model};
use oxivault_signer_screen::Color;
use oxivault_signer_simulator::{read, Seen};
use rsemu_dev_stm32::watch;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::time::Instant;
use wltemu::drive::script;
use wltemu::drive::{Driver, Rect};
use wltemu::wallet::{self, Engine, OpenOptions};

pub const MS: u64 = 1_000_000;
/// So long without a change, in milliseconds, and a page is whole.
pub const SETTLED: u64 = 60;
/// The screen below the official firmware's status bar and left of its scroll bar.
pub const BODY: Rect = Rect {
    x: 0,
    y: 16,
    w: 310,
    h: 224,
};
/// The official firmware sets its text in bands of this height below the status bar.
const BAND: u16 = 22;

pub fn official_image(model: Model, file: &Path) -> Vec<u8> {
    let bytes = std::fs::read(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    if matches!(model, Model::Mk4) {
        let name = file
            .file_name()
            .and_then(|name| name.to_str())
            .expect("an image name");
        let expected = include_str!("../../scripts/mk4.sha256")
            .lines()
            .filter_map(|line| line.split_once("  "))
            .find_map(|(digest, listed)| (name == listed).then_some(digest))
            .expect("the pinned Mk4 image");
        let digest: String = sha256(&bytes)
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect();
        assert_eq!(digest, expected, "{name} has changed");
    }
    bytes
}

/// The key for a character, and the one that has to be held with it.
fn key_for(c: char) -> (Option<&'static str>, &'static str) {
    // What is printed on the keys. A blank is a key that gives nothing. The first row has their names.
    const KEYS: &str = "1234567890qwertyuiopasdfghjkl'zxcvbnm,./";
    const LAYERS: [(Option<&str>, &str); 3] = [
        (None, KEYS),
        (Some("shift"), "!@#$%^&*()QWERTYUIOPASDFGHJKL\"ZXCVBNM<>?"),
        (Some("symbol"), "!@#$%^&*()-_`   []{}+  =:;~|\\\"       <>?"),
    ];
    if c == ' ' {
        return (None, "space");
    }
    let places = LAYERS.map(|(layer, letters)| (layer, letters.chars().position(|l| l == c)));
    let (layer, place) = *places.iter().find(|(_, p)| p.is_some()).expect("no key");
    let place = place.expect("a place");
    (layer, &KEYS[place..=place])
}

pub struct Bench {
    pub d: Driver,
    pub model: Model,
    reader: Reader,
    out: PathBuf,
    shots: u32,
}

impl Bench {
    /// A unit fresh from the soldering line, its flash holding `image` with its boot program.
    pub fn new(image: &Path, out: &Path) -> Self {
        Self::on(Model::Q, image, out)
    }

    pub fn on(model: Model, image: &Path, out: &Path) -> Self {
        let bytes = official_image(model, image);
        let opts = OpenOptions {
            engine: Engine::Jit,
            ..OpenOptions::default()
        };
        let board = match model {
            Model::Q => "coldcard-q1",
            Model::Mk4 => "coldcard-mk4",
        };
        let unit = wallet::open_opts(board, &bytes, opts).expect("the unit");
        std::fs::create_dir_all(out).expect("folder for pictures");
        Self {
            d: Driver::new(unit),
            model,
            reader: Reader::new(),
            out: out.to_path_buf(),
            shots: 0,
        }
    }

    pub fn load(&mut self, state: &Path) {
        let bytes = std::fs::read(state).unwrap_or_else(|e| panic!("{}: {e}", state.display()));
        self.d.load_state(&bytes).expect("saved state");
        // The time before it does not count for the watchdog.
        self.run(100);
        watch::HUNGRY.store(0, Ordering::Relaxed);
    }

    pub fn save(&mut self, state: &Path) {
        std::fs::write(state, self.d.save_state().expect("state")).expect("write the state");
    }

    pub fn run(&mut self, ms: u64) {
        self.d.run(ms * MS).expect("the emulator");
    }

    pub fn scenario(&mut self, text: &str) {
        let scenario = script::parse(text).expect("a scenario");
        let mut host = script::MemoryHost::default();
        let outcome = script::run(&scenario, &mut self.d, &mut host);
        for line in host.log {
            println!("{line}");
        }
        for (name, bytes) in host.files {
            self.keep(&name, &bytes);
        }
        if !outcome.passed() {
            self.picture("scenario-stopped");
            panic!("{:?}: {}", outcome.failure(), self.text());
        }
    }

    pub fn press(&mut self, key: &str) {
        let key = self.key_name(key);
        self.d.press(key).unwrap_or_else(|e| panic!("{key}: {e}"));
    }

    pub fn key_name<'a>(&self, key: &'a str) -> &'a str {
        match (self.model, key) {
            (Model::Mk4, "enter") => "ok",
            (Model::Mk4, "cancel") => "x",
            (Model::Mk4, "up") => "5",
            (Model::Mk4, "down") => "8",
            (Model::Mk4, "left") => "7",
            (Model::Mk4, "right") => "9",
            (Model::Mk4, "delete") => "x",
            _ => key,
        }
    }

    /// Hold a key until the screen says these words. They must stay while the key is still down.
    pub fn held(&mut self, key: &str, words: &str, seconds: u64) {
        let key = self.key_name(key);
        self.d.hold(key).expect("a key");
        self.wait(words, seconds);
        self.run(1000);
        self.d.release(key).expect("a key");
        self.run(100);
        assert!(self.says(words), "{key} was taken for a press");
    }

    /// The power button, which is not one of the keyboard.
    pub fn power_button(&mut self) {
        self.d.wallet().power_button(true);
        self.run(100);
        self.d.wallet().power_button(false);
    }

    pub fn keys(&mut self, text: &str) {
        for c in text.chars() {
            self.press(&c.to_string());
        }
    }

    /// Types any text into our firmware, with Shift and Symbol as on the keys of the device.
    pub fn text_keys(&mut self, text: &str) {
        if matches!(self.model, Model::Mk4) {
            self.mk4_steps(&crate::mk4::character_steps(text));
            return;
        }
        for c in text.chars() {
            let (layer, key) = key_for(c);
            if let Some(layer) = layer {
                self.d.hold(layer).expect("a key");
                self.run(50);
            }
            self.press(key);
            if let Some(layer) = layer {
                self.d.release(layer).expect("a key");
                self.run(50);
            }
        }
    }

    /// From our first page to the wallet of the test words.
    pub fn unlock(&mut self) {
        self.unlock_but_for_enter();
        self.finish_characters();
        self.wait("Wallet 1ddb040f", 120);
    }

    pub fn unlock_but_for_enter(&mut self) {
        if matches!(self.model, Model::Mk4) {
            self.mk4_steps(&crate::mk4::unlock_steps());
            return;
        }
        self.wait("For test coins only", 60);
        self.press("enter");
        self.wait("Type the words", 10);
        self.press("enter");
        for word in WORDS.split(' ') {
            self.keys(&word[..4]);
            self.press("enter");
        }
        self.press("enter");
        self.wait("Type the passphrase", 10);
        self.text_keys("TREZOR");
    }

    pub fn finish_characters(&mut self) {
        if matches!(self.model, Model::Mk4) {
            self.press("0");
            self.settle();
        }
        self.press("enter");
    }

    pub(crate) fn mk4_steps(&mut self, script: &str) {
        for line in script.lines() {
            if let Some(digits) = line.strip_prefix("type ") {
                for digit in digits.chars() {
                    self.press(&digit.to_string());
                    self.settle();
                }
            } else {
                assert_eq!(line, "enter");
                self.press("enter");
                self.settle();
            }
        }
    }

    /// Keep a picture of the screen, numbered in order.
    pub fn picture(&mut self, name: &str) {
        self.shots += 1;
        let file = self.out.join(format!("{:03}-{name}.png", self.shots));
        std::fs::write(file, self.d.png()).expect("write the picture");
    }

    /// The official firmware's text, one band at a time.
    pub fn text(&self) -> String {
        if matches!(self.model, Model::Mk4) {
            return crate::reader::mk4_stock(self.d.frame());
        }
        let mut all = Vec::new();
        for band in 0..BODY.h / BAND {
            let r = Rect {
                x: 0,
                y: BODY.y + band * BAND,
                w: BODY.w,
                h: BAND,
            };
            all.push(self.reader.read(&self.d.bitmap_in(r)).join(" "));
        }
        all.join("\n")
    }

    /// What the display shows, as a frame of our own screens, if it has only their colours. It keeps 5 or
    /// 6 bits of each part of a colour.
    pub fn frame(&self) -> Option<Vec<u8>> {
        let near = |a: u8, b: u8| a.abs_diff(b) < 9;
        let color = |p: &[u8; 4]| {
            let same = |c: &Color| (0..3).all(|i| near(p[i], c.rgb()[i]));
            Color::ALL.into_iter().find(same)
        };
        let four = |p: &[[u8; 4]]| {
            p.iter()
                .try_fold(0, |byte, p| Some(byte << 2 | color(p)? as u8))
        };
        self.d
            .frame()
            .rgba
            .as_chunks()
            .0
            .chunks(4)
            .map(four)
            .collect()
    }

    /// The text of one of our own screens, if this is one.
    pub fn ours(&self) -> Option<Seen> {
        if matches!(self.model, Model::Mk4) {
            return crate::oled::read(self.d.frame());
        }
        read(&self.frame()?)
    }

    /// The next instruction is the first place of the image with these bytes, or none at all.
    pub fn goto(&mut self, bytes: &[u8]) {
        let image = crate::roads::flash(self, 0x0802_4000, 200 << 10);
        let place =
            (0..image.len() / 2).find(|at| !bytes.is_empty() && image[2 * at..].starts_with(bytes));
        let nowhere = 0x6000_0000;
        let address = place.map_or(nowhere, |place| 0x0802_4000 + 2 * place as u32);
        assert!(place.is_some() || bytes.is_empty(), "no such instruction");
        println!("the program goes on at {address:#x}");
        self.d.wallet().core().expect("a processor").set_pc(address);
    }

    /// Whether the wire that cuts the power says so: PC0, an output, is high.
    pub fn power_cut(&self) -> bool {
        let port = crate::roads::flash(self, 0x4800_0800, 0x18);
        port[0] & 3 == 1 && port[0x14] & 1 == 1
    }

    /// From now on, pictures go to this folder.
    pub fn pictures_to(&mut self, folder: &Path) {
        std::fs::create_dir_all(folder).expect("a folder");
        self.out = folder.to_path_buf();
    }

    pub fn scanner(&self) -> &wltemu::wallet::coldcard::qr::Camera {
        self.d.wallet().scanner().expect("a scanner")
    }

    /// The names of all files on the upper card.
    pub fn names(&self) -> Vec<String> {
        let card = self.d.wallet().card(0).expect("a card");
        let list = wltemu::fat::list(&card, "/").expect("a list");
        let mut names: Vec<_> = list.into_iter().map(|file| file.name).collect();
        names.sort();
        names
    }

    /// A file on the upper card.
    pub fn saved(&self, name: &str) -> Vec<u8> {
        let card = self.d.wallet().card(0).expect("a card");
        wltemu::fat::read(&card, name).unwrap_or_else(|e| panic!("{name}: {e:?}"))
    }

    /// The folder of the pictures.
    pub fn out(&self) -> &Path {
        &self.out
    }

    /// Leaves something beside the pictures.
    pub fn keep(&self, name: &str, bytes: &[u8]) {
        std::fs::write(self.out.join(name), bytes).expect("write it");
    }

    /// Whether one of our own screens says this, or the official firmware.
    pub fn says(&self, words: &str) -> bool {
        let adapted;
        let words = if matches!(self.model, Model::Mk4) {
            adapted = words.replace("Enter: ", "OK ").replace("Cancel: ", "X ");
            &adapted
        } else {
            words
        };
        match self.ours() {
            Some(s) => format!("{}\n{}\n{}", s.title, s.rows.join(" "), s.keys).contains(words),
            None => self.text().contains(words),
        }
    }

    /// Run until the screen says these words, or stop the journey.
    pub fn wait(&mut self, words: &str, seconds: u64) {
        self.wait_for(words, seconds, |b| b.says(words));
    }

    /// An empty card into slot 0, the upper one, or 1.
    pub fn blank_card(&mut self, slot: usize) {
        self.card(slot, &[]);
    }

    /// A card with these files into slot 0, the upper one, or 1.
    pub fn card(&mut self, slot: usize, files: &[(&str, &[u8])]) {
        let mut card = wltemu::fat::format(32 << 20, "CARD").expect("a card");
        for (name, bytes) in files {
            wltemu::fat::write(&mut card, name, bytes).expect("a file");
        }
        self.d
            .wallet_mut()
            .insert_card(slot, &card)
            .expect("the card in");
    }

    /// Enter, and again if the page with these words is still there.
    pub fn enter_past(&mut self, words: &str) {
        for _ in 0..3 {
            self.press("enter");
            for _ in 0..25 {
                self.run(100);
                if !self.says(words) {
                    return;
                }
            }
        }
        panic!("{words:?} stays");
    }

    /// Types the PIN where the official firmware asks for its first part.
    pub fn stock_pin(&mut self) {
        self.run(500);
        self.keys(PIN[0]);
        self.press("enter");
        if matches!(self.model, Model::Mk4) {
            self.wait("Recognize these", 30);
            self.run(1000);
            self.press("enter");
            self.wait("Enter rest of PIN", 30);
        } else {
            self.wait("Enter second part", 30);
        }
        self.run(1000);
        self.keys(PIN[1]);
        self.press("enter");
        self.run(500);
    }

    /// Runs until the screen stays as it is, for [`SETTLED`]. While a page is still on its way to the
    /// display, nobody looks at the keys.
    pub fn settle(&mut self) {
        for _ in 0..20 {
            let before = self.d.frame().generation;
            self.run(SETTLED);
            if self.d.frame().generation == before {
                return;
            }
        }
    }

    pub fn wait_gone(&mut self, words: &str, seconds: u64) {
        self.wait_for(words, seconds, |b| !b.says(words));
    }

    pub fn wait_for(&mut self, what: &str, seconds: u64, done: impl Fn(&Self) -> bool) {
        let began = (Instant::now(), self.d.now_ns());
        for _ in 0..seconds * 10 {
            if done(self) {
                let device = (self.d.now_ns() - began.1) / MS;
                println!(
                    "{what}: {device} ms, here {} ms",
                    began.0.elapsed().as_millis()
                );
                self.settle();
                return;
            }
            self.run(100);
        }
        self.picture("stuck");
        self.save(&self.out.join("stuck.state").clone());
        panic!(
            "waited {seconds} s for {what:?}; the screen says:\n{}\n{:?}\n{}",
            self.text(),
            self.ours(),
            self.d.wallet().diag()
        );
    }
}
