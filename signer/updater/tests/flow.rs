//! The whole updater on a device made of models: a card that a FAT library has written, an outer memory
//! that loses data like the real one, and a boot program that is as strict as the real one.

#[path = "../../simulator/src/reader.rs"]
mod reader;

use fatfs::{FatType, FileSystem, FormatVolumeOptions, FsOptions};
use oxivault_signer_core::Model;
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_image as image;
use oxivault_signer_screen::{Event, Frame, Off, Panel, Press};
use oxivault_signer_updater::{
    run, Blocks, Bus, CardError, Machine, Outer, Pin, Reason, Way, BLOCK,
};
use std::io::{Cursor, Write};

/// The colour of each pixel, as the reader of the screens wants it.
fn pixels(frame: &[u8]) -> Vec<u8> {
    let four = |byte: &u8| [6, 4, 2, 0].map(|shift| byte >> shift & 3);
    frame.iter().flat_map(four).collect()
}

/// A page: its title, its rows and what the keys do.
fn text(frame: &[u8]) -> String {
    let seen = reader::read(frame).expect("text in its place");
    format!("{}|{}|{}", seen.title, seen.rows.join(" "), seen.keys)
}

const OWN_DATE: [u8; 8] = [0x26, 0x12, 0x25, 0, 0, 0, 0, 0];
const PIN: &str = "12-3456";

/// The outer memory with the limits of its data sheet. It refreshes itself only between two uses. If one
/// use is longer than 8 microseconds, it loses data.
struct Memory {
    words: Vec<u32>,
    /// How long this use has been going on, in cycles of the core.
    used: u32,
    lost: u32,
}

impl Memory {
    const LONGEST_USE: u32 = 8 * 120;

    fn new() -> Self {
        Memory {
            words: vec![0xdead_beef; (8 << 20) / 4],
            used: 0,
            lost: 0,
        }
    }

    fn access(&mut self, place: usize) {
        assert!(
            place < (8 << 20) / 4 - 512,
            "this belongs to the boot program"
        );
        self.used += if self.used == 0 { 28 + 16 } else { 16 };
        if self.used > Self::LONGEST_USE {
            // Some row somewhere has waited too long.
            let row = self.lost as usize * 7919 % self.words.len();
            self.words[row] ^= 1 << (self.lost % 32);
            self.words[place] ^= 0x10;
            self.lost += 1;
        }
    }
}

impl Bus for Memory {
    fn store(&mut self, place: usize, word: u32) {
        self.access(place);
        self.words[place] = word;
    }
    fn load(&mut self, place: usize) -> u32 {
        self.access(place);
        self.words[place]
    }
    fn pause(&mut self, cycles: u32) {
        // 16 cycles of the memory's clock until the use ends, and 50 ns.
        if cycles >= 38 {
            self.used = 0;
        }
    }
}

struct Bench {
    /// None is an empty slot.
    card: Option<Vec<u8>>,
    /// After this many blocks somebody pulls the card.
    pulled_after: usize,
    outer: Outer<Memory>,
    model: Model,
    keys: Vec<Press>,
    /// The pixels of every page.
    shown: Vec<Vec<u8>>,
    left: u32,
    blank: bool,
    /// The right PIN.
    pin: Vec<u8>,
    logged_in: bool,
    /// What the boot program was asked to install.
    installed: Option<Vec<u8>>,
}

impl Bench {
    fn new(card: Vec<u8>) -> Self {
        Bench {
            card: Some(card),
            pulled_after: usize::MAX,
            outer: Outer::new(Memory::new()),
            model: Model::Q,
            keys: Vec::new(),
            shown: Vec::new(),
            left: 13,
            blank: false,
            pin: PIN.into(),
            logged_in: false,
            installed: None,
        }
    }

    /// Runs the updater with these keys. When they are used up, the power button is pressed.
    fn run(&mut self, keys: &[Press]) -> Way {
        self.keys = keys.iter().rev().copied().collect();
        self.shown.clear();
        let model = self.model;
        run(
            self,
            &mut Frame::new(),
            &Secp256k1,
            model,
            &OWN_DATE,
            Reason::Asked,
        )
    }

    fn said(&self, words: &str) -> bool {
        self.shown
            .iter()
            .rev()
            .any(|page| text(page).contains(words))
    }

    fn pages(&self) -> Vec<String> {
        self.shown.iter().map(|page| text(page)).collect()
    }
}

impl Panel for Bench {
    fn show(&mut self, frame: &Frame) {
        self.shown.push(frame.bytes().to_vec());
    }
    fn wait(&mut self) -> Result<Event, Off> {
        self.keys.pop().map(Event::Key).ok_or(Off)
    }
}

impl Blocks for Bench {
    fn block(&mut self, number: u32, bytes: &mut [u8; BLOCK]) -> Result<(), CardError> {
        if self.pulled_after == 0 {
            return Err(CardError::Broken);
        }
        self.pulled_after -= 1;
        let card = self.card.as_ref().ok_or(CardError::Missing)?;
        let block = card.as_chunks().0.get(number as usize);
        *bytes = *block.ok_or(CardError::Broken)?;
        Ok(())
    }
}

impl Machine for Bench {
    fn card(&mut self) -> Result<(), CardError> {
        self.card.as_ref().map(|_| ()).ok_or(CardError::Missing)
    }
    fn store(&mut self, place: u32, words: &[u32]) {
        self.outer.store(place, words);
    }
    fn load(&mut self, place: u32, words: &mut [u32]) {
        self.outer.load(place, words);
    }
    fn pin(&mut self) -> Result<Pin, i32> {
        Ok(Pin {
            left: self.left,
            blank: self.blank,
        })
    }
    fn login(&mut self, pin: &[u8; 32], length: usize) -> Result<bool, i32> {
        self.logged_in = pin[..length] == self.pin && !self.blank;
        self.left = if self.logged_in { 13 } else { self.left - 1 };
        Ok(self.logged_in)
    }
    fn set_first(&mut self, pin: &[u8; 32], length: usize) -> Result<(), i32> {
        assert!(self.blank);
        self.pin = pin[..length].into();
        self.blank = false;
        Ok(())
    }
    /// Takes a distance from the start of the memory, and refuses an address.
    fn install(&mut self, start: u32, length: u32) -> i32 {
        if !self.logged_in
            || start >= 8 << 20
            || start + length > (8 << 20) - 2048
            || !start.is_multiple_of(4)
        {
            return -104;
        }
        let mut words = vec![0; length as usize / 4];
        self.outer.load(start, &mut words);
        self.installed = Some(words.iter().flat_map(|w| w.to_le_bytes()).collect());
        0
    }
    fn forget(&mut self) {
        self.logged_in = false;
    }
}

/// An image with something in it that is not the same everywhere.
fn an_image() -> Vec<u8> {
    an_image_of(300_000)
}

fn an_image_of(length: u32) -> Vec<u8> {
    an_image_for(length, Model::Q)
}

fn an_image_for(length: u32, model: Model) -> Vec<u8> {
    let mut program: Vec<u8> = (0..length)
        .map(|i| (i.wrapping_mul(i) >> 7) as u8)
        .collect();
    program[0x3f80..0x4000].fill(0);
    let mut header = image::Header::new(*b"3.0.0\0\0\0", OWN_DATE);
    header.devices = model.hardware_bit();
    image::image(&program, &header)
}

/// A card with these files. The first two are written in turns, so that their clusters lie mixed.
fn card(kind: FatType, files: &[(&str, &[u8])]) -> Vec<u8> {
    let megabytes = match kind {
        FatType::Fat12 => 4,
        FatType::Fat16 => 32,
        FatType::Fat32 => 64,
    };
    let mut disk = Cursor::new(vec![0; megabytes << 20]);
    fatfs::format_volume(&mut disk, FormatVolumeOptions::new().fat_type(kind)).unwrap();
    let volume = FileSystem::new(&mut disk, FsOptions::new()).unwrap();
    let root = volume.root_dir();
    let mut open: Vec<_> = files
        .iter()
        .map(|(name, _)| root.create_file(name).unwrap())
        .collect();
    for part in 0..files
        .iter()
        .map(|f| f.1.len().div_ceil(9000))
        .max()
        .unwrap_or(0)
    {
        for (file, (_, bytes)) in open.iter_mut().zip(files) {
            file.write_all(bytes.chunks(9000).nth(part).unwrap_or(&[]))
                .unwrap();
        }
    }
    drop(open);
    drop(root);
    volume.unmount().unwrap();
    disk.into_inner()
}

fn typed(pin: &str) -> Vec<Press> {
    let mut keys: Vec<Press> = pin
        .bytes()
        .map(|b| {
            if b == b'-' {
                Press::Enter
            } else {
                Press::Letter(b)
            }
        })
        .collect();
    keys.push(Press::Enter);
    keys
}

/// Choose the file, want it, type the PIN, and confirm.
fn all_the_way() -> Vec<Press> {
    [
        vec![Press::Enter, Press::Enter],
        typed(PIN),
        vec![Press::Enter],
    ]
    .concat()
}

#[test]
fn installs_from_every_kind_of_card() {
    let other = vec![7; 100_000];
    let long = "2026-12-25T0000-v3.0.0-a-name-as-long-as-the-vendor-makes-them.dfu";
    let name = &long[long.len() - 63..];
    // Cut off where the screen ends, this one would look like firmware.
    let longer = format!("{name}.txt");
    for model in [Model::Q, Model::Mk4] {
        let image = an_image_for(300_000, model);
        let file = image::wrap(&image);
        for kind in [FatType::Fat12, FatType::Fat16, FatType::Fat32] {
            let files: [(&str, &[u8]); 3] = [("notes.txt", &other), (&longer, b""), (name, &file)];
            let mut bench = Bench::new(card(kind, &files));
            bench.model = model;
            bench.run(&all_the_way());
            assert!(bench.said("File 1 of 1"), "{:?}", bench.pages());
            assert!(bench.said("Developer firmware|Version 3.0.0"));
            assert_eq!(
                bench.installed.as_deref(),
                Some(&image[..]),
                "{:?}",
                bench.pages().last()
            );
            assert_eq!(bench.outer.into_bus().lost, 0);
        }
    }
}

/// Without this, the test above would not show that the pauses matter.
#[test]
fn the_memory_loses_data_without_pauses() {
    let mut memory = Memory::new();
    for place in 0..512 {
        memory.store(place, place as u32);
    }
    assert!(memory.lost > 0);
}

/// Every refusal says why and installs nothing, and after it a good file can still be installed.
fn refused(bad: &[u8], says: &str) {
    let good = image::wrap(&an_image());
    let mut bench = Bench::new(card(
        FatType::Fat16,
        &[("bad.dfu", bad), ("good.dfu", &good)],
    ));
    bench.run(&all_the_way());
    assert!(bench.said(says), "{says}: {:?}", bench.pages());
    assert_eq!(bench.installed, None);
    let again = [vec![Press::Enter, Press::Enter, Press::Down], all_the_way()].concat();
    bench.run(&again);
    assert!(bench.installed.is_some(), "{:?}", bench.pages());
}

#[test]
fn refuses_what_is_no_firmware_for_this_device() {
    // The second is made as short as an image can be, as ours are.
    for length in [300_000, 100_000] {
        for wrong in image::wrong::files(&an_image_of(length)) {
            refused(&wrong.file, wrong.says);
        }
    }
}

#[test]
fn refuses_one_changed_bit_anywhere() {
    let file = image::wrap(&an_image());
    for i in 0..50 {
        refused(&image::wrong::bit(&file, i), "Not installed");
    }
}

#[test]
fn a_card_can_be_missing_empty_strange_or_pulled() {
    let good = image::wrap(&an_image());
    let full = card(FatType::Fat16, &[("good.dfu", &good)]);
    let mut bench = Bench::new(card(FatType::Fat16, &[]));
    bench.run(&[]);
    assert!(bench.said("There is no firmware on this card."));
    bench.card = Some(vec![0; 1 << 20]);
    bench.run(&[]);
    assert!(bench.said("not in FAT format"));
    bench.card = None;
    bench.run(&[]);
    assert!(bench.said("Put a card"));
    assert!(bench.run(&[Press::Cancel]) == Way::On);
    bench.card = Some(full);
    for blocks in [0, 1, 2, 40, 300, 590] {
        bench.pulled_after = blocks;
        bench.run(&all_the_way());
        assert!(
            bench.said("The card cannot be read"),
            "{blocks}: {:?}",
            bench.pages()
        );
        assert_eq!(bench.installed, None);
    }
    bench.pulled_after = usize::MAX;
    bench.run(&all_the_way());
    assert!(bench.installed.is_some());
}

#[test]
fn asks_before_each_of_the_last_attempts() {
    let good = image::wrap(&an_image());
    let mut bench = Bench::new(card(FatType::Fat16, &[("good.dfu", &good)]));
    bench.left = 9;
    let start = vec![Press::Enter, Press::Enter];
    let wrong = [typed("11-1111"), vec![Press::Enter]].concat();
    // Two wrong ones without a question. The third one has a page before it, where Enter means yes.
    bench.run(
        &[
            start.clone(),
            wrong.clone(),
            wrong.clone(),
            vec![Press::Cancel],
        ]
        .concat(),
    );
    assert_eq!(bench.left, 7);
    assert!(bench
        .pages()
        .last()
        .unwrap()
        .starts_with("Firmware on the card"));
    assert!(bench.pages()[bench.shown.len() - 2].starts_with("Few attempts left|7 attempts left"));
    let all = [start, vec![Press::Enter], typed(PIN), vec![Press::Enter]].concat();
    bench.run(&all);
    assert!(bench.installed.is_some(), "{:?}", bench.pages());
}

#[test]
fn a_device_without_a_pin_gets_one_first() {
    let good = image::wrap(&an_image());
    let mut bench = Bench::new(card(FatType::Fat16, &[("good.dfu", &good)]));
    bench.blank = true;
    let new = "98-765432";
    let keys = [
        vec![Press::Enter; 3],
        // Two different ones set nothing.
        [typed(new), typed("98-765431"), vec![Press::Enter]].concat(),
        [typed(new), typed(new), typed(new), vec![Press::Enter]].concat(),
    ]
    .concat();
    bench.run(&keys);
    assert!(bench.said("The second time it was another one."));
    assert_eq!(bench.pin, new.as_bytes());
    assert!(bench.installed.is_some(), "{:?}", bench.pages());
}

/// The road over USB, with the real program of the computer's side.
#[cfg(feature = "usb")]
mod usb {
    use super::*;
    use oxivault_signer_image::send::{send, Plug, User};
    use oxivault_signer_updater::{Report, Session};

    /// A wire straight into the updater.
    struct Wire {
        bench: Bench,
        session: Session,
        answer: Option<Report>,
    }

    impl Wire {
        fn new() -> Self {
            Wire {
                bench: Bench::new(Vec::new()),
                session: Session::new(Model::Q),
                answer: None,
            }
        }
    }

    impl Plug for Wire {
        fn send(&mut self, report: &Report) -> Result<(), String> {
            assert!(self.answer.is_none(), "it asks before it has the answer");
            self.answer = self.session.answer(&mut self.bench, &Secp256k1, report);
            Ok(())
        }
        fn receive(&mut self) -> Result<Report, String> {
            self.answer.take().ok_or("no answer".into())
        }
        fn again(&mut self) -> Result<(), String> {
            unreachable!("this is the updater already")
        }
    }

    /// Says yes to so many questions, and then no.
    struct Yes {
        times: usize,
        pins: Vec<&'static str>,
        heard: Vec<String>,
    }

    impl User for Yes {
        fn agrees(&mut self, question: &str) -> bool {
            self.heard.push(question.into());
            self.times = self.times.saturating_sub(1);
            self.times > 0
        }
        fn pin(&mut self) -> Option<[Vec<u8>; 2]> {
            let (first, second) = self.pins.pop()?.split_once('-')?;
            Some([first.into(), second.into()])
        }
    }

    fn try_it(file: &[u8], left: u32, times: usize, pins: &[&'static str]) -> (Wire, Yes, String) {
        let mut wire = Wire::new();
        wire.bench.left = left;
        let mut user = Yes {
            times,
            pins: pins.to_vec(),
            heard: Vec::new(),
        };
        let result = send(&mut wire, &mut user, file);
        (wire, user, result.err().unwrap_or_default())
    }

    #[test]
    fn a_computer_installs_and_cannot_leave_a_step_out() {
        let image = an_image();
        let file = image::wrap(&image);
        let (wire, user, _) = try_it(&file, 13, 9, &[PIN]);
        assert_eq!(wire.bench.installed.as_deref(), Some(&image[..]));
        assert!(user.heard[0].contains("a developer's firmware, version 3.0.0, made 2026-12-25."));
        assert_eq!(wire.bench.outer.into_bus().lost, 0);
        // A no to either question.
        for times in [1, 2] {
            let (mut wire, _, end) = try_it(&file, 13, times, &[PIN]);
            assert_eq!(end, "stopped");
            // The login ends with it, and the image must be sent again.
            assert!(!wire.bench.logged_in);
            let mut report = [0; 64];
            report[0] = b'I';
            wire.send(&report).unwrap();
            assert_ne!(wire.receive().unwrap()[1], 0);
            assert_eq!(wire.bench.installed, None);
        }
        // Any request out of its turn.
        let whole = {
            let mut wire = Wire::new();
            let mut user = Yes {
                times: 1,
                pins: Vec::new(),
                heard: Vec::new(),
            };
            assert!(send(&mut wire, &mut user, &file).is_err());
            wire
        };
        let mut wire = whole;
        for letter in *b"IPFEx" {
            let mut report = [0; 64];
            report[0] = letter;
            wire.send(&report).unwrap();
            assert_ne!(wire.receive().unwrap()[1], 0);
        }
        assert_eq!(wire.bench.installed, None);
    }

    #[test]
    fn cable_stops_at_seven() {
        let file = image::wrap(&an_image());
        for left in [13, 7, 1] {
            let (mut wire, user, end) = try_it(&file, left, 99, &["11-11"; 7]);
            let floor = left.min(7);
            assert_eq!(wire.bench.left, floor);
            assert_eq!(user.pins.len(), 7 - (left - floor) as usize);
            assert!(end.contains("pages on the device"), "{end}");
            // Ignore the sender and try every letter followed by a validly formed PIN.
            let mut pin = [0; 64];
            pin[..15].copy_from_slice(b"P\x0211\0\0\0\0\x0211\0\0\0\0");
            for letter in b"FAP".iter().copied().chain(0..=255) {
                let mut report = [0; 64];
                report[0] = letter;
                wire.send(&report).unwrap();
                if matches!(letter, b'A' | b'P' | b'F') {
                    assert_eq!(wire.receive().unwrap()[1], 1);
                } else {
                    let _ = wire.receive();
                }
                wire.send(&pin).unwrap();
                let answer = wire.receive().unwrap();
                assert_eq!(answer[1], 1);
                assert!(answer[2..].starts_with(end.as_bytes()));
                assert_eq!(wire.bench.left, floor);
            }
        }
    }

    #[test]
    fn a_computer_gets_the_same_refusals() {
        let mut file = image::wrap(&an_image());
        let (_, _, end) = try_it(&file[..file.len() - 1], 13, 9, &[PIN]);
        assert_eq!(end, "This is not a firmware file.");
        file[200_000] ^= 1;
        let (wire, _, end) = try_it(&file, 13, 9, &[PIN]);
        assert_eq!(end, "The file is damaged. Copy it to the card again.");
        assert_eq!(wire.bench.installed, None);
        image::sum_again(&mut file);
        let (_, _, end) = try_it(&file, 13, 9, &[PIN]);
        assert!(end.starts_with("The signature is wrong."));
        let mut wire = Wire::new();
        wire.bench.blank = true;
        let mut user = Yes {
            times: 9,
            pins: Vec::new(),
            heard: Vec::new(),
        };
        assert!(send(&mut wire, &mut user, &file)
            .unwrap_err()
            .contains("no PIN"));
    }
}
