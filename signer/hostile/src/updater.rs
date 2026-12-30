//! The updater: firmware files that are damaged or made by somebody dishonest, on cards that are damaged or
//! change, with a memory that does not keep everything, any keys, and the boot program's side of the PIN. The
//! same files also come over the USB road, through a wire that loses, repeats and changes reports.
//!
//! The boot program of this model is the oracle: when it is asked to install something, the memory must hold a
//! whole good image, by a second reading of the format, and the user must have seen it and wanted it.

use crate::card::{change, names};
use crate::disk::{Disk, FORMATTED};
use crate::input::Input;
use crate::seen;
use bitcoin::hashes::{sha256d, Hash};
use k256::ecdsa::signature::hazmat::{PrehashSigner, PrehashVerifier};
use k256::ecdsa::{Signature, SigningKey, VerifyingKey};
use oxivault_signer_core::{Model, Verifier};
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_files::{Block, Blocks, CardError, CardError::*, BLOCK};
use oxivault_signer_image::send::{send, Plug, User};
use oxivault_signer_image::{image, sign, sum_again, wrap_for, Header, FLASH};
use oxivault_signer_screen::{Event, Frame, Off, Panel, Press};
use oxivault_signer_updater::{run as update, Machine, Pin, Reason, Report, Session, Way, REPORT};
use std::cell::RefCell;
use std::io::Write;
use std::sync::LazyLock;

const PIN: [&[u8]; 2] = [b"12", b"3456"];
const OWN_DATE: [u8; 8] = [0x26, 0x12, 0x25, 0, 0, 0, 0, 0];
/// The updater must not touch the first half of the outer memory, nor the end that belongs to the boot program.
const MEMORY: std::ops::Range<u32> = 0x40_0000..0x7f_f800;
/// The vendor's public key for developers, whose private key everybody has.
const DEVELOPER: [u8; 65] = [
    4, 0xb4, 0xcb, 0x41, 0x26, 0xf7, 0xe1, 0x6c, 0xf3, 0x8f, 0xf2, 0xb4, 0x71, 0x1d, 0xfb, 0x23,
    0x01, 0x0d, 0x76, 0xd6, 0x66, 0xa7, 0x8a, 0xa3, 0x6c, 0x9b, 0x53, 0xf9, 0xf6, 0x7b, 0x58, 0x18,
    0x05, 0x58, 0x0b, 0x3b, 0xe9, 0x31, 0xc4, 0x9f, 0xb8, 0x44, 0x04, 0x3c, 0x11, 0x96, 0x08, 0x0f,
    0x47, 0x81, 0x25, 0xed, 0x37, 0x7a, 0x23, 0x9e, 0x4a, 0xaf, 0xb7, 0x18, 0x38, 0xba, 0x38, 0x04,
    0xda,
];

/// Stands in for the vendor, whose private keys nobody here has.
static VENDOR: LazyLock<SigningKey> =
    LazyLock::new(|| SigningKey::from_slice(&[0x55; 32]).unwrap());

/// Takes the signatures of the stand-in for those of the vendor's own keys.
struct WithVendor;

impl Verifier for WithVendor {
    fn verify(&self, key: &[u8; 64], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        if key[..] == DEVELOPER[1..] {
            return Secp256k1.verify(key, digest, signature);
        }
        let point = VENDOR.verifying_key().to_sec1_point(false);
        Secp256k1.verify(point.as_bytes()[1..].try_into().unwrap(), digest, signature)
    }
}

/// What an image has signed.
fn digest(image: &[u8]) -> [u8; 32] {
    sha256d::Hash::hash(&[&image[..0x3fc0], &image[0x4000..]].concat()).to_byte_array()
}

fn sign_as(vendor: bool, image: &mut [u8]) {
    if !vendor {
        return sign(image);
    }
    let made: Signature = VENDOR.sign_prehash(&digest(image)).unwrap();
    image[0x3fc0..0x4000].copy_from_slice(&made.to_bytes());
}

fn number(bytes: &[u8], at: usize) -> usize {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize
}

/// The image in a good DfuSe file.
fn unwrapped(file: &[u8]) -> Option<&[u8]> {
    let mut summed = file.to_vec();
    if file.len() < 309 {
        return None;
    }
    sum_again(&mut summed);
    let (head, rest) = file.split_at(293);
    let (image, tail) = rest.split_at(rest.len() - 16);
    let good = summed == file
        && head.starts_with(b"DfuSe\x01")
        && number(head, 6) == file.len() - 16
        && &head[10..17] == b"\x01Target"
        && number(head, 277) == 8 + image.len()
        && number(head, 281) == 1
        && number(head, 285) == FLASH as usize
        && number(head, 289) == image.len()
        && &tail[6..12] == b"\x1a\x01UFD\x10";
    good.then_some(image)
}

/// What the pages must say about an image that this device may install: who has signed it, its version, and
/// whether it forbids older ones. None for all other images.
fn version(image: &[u8]) -> Option<(&'static str, String, bool)> {
    let right_size =
        (0x4_0000..=0x1e_0000).contains(&image.len()) && image.len().is_multiple_of(512);
    if !right_size {
        return None;
    }
    let header = &image[0x3f80..0x4000];
    let official = number(header, 20) != 0;
    let forbids = number(header, 28) & 1 != 0;
    let good = number(header, 0) == 0xcc00_1234
        && number(header, 20) < 6
        && number(header, 24) == image.len()
        && (official || !forbids)
        && number(header, 32) & 0x10 != 0;
    let key = match official {
        true => *VENDOR.verifying_key(),
        false => VerifyingKey::from_sec1_bytes(&DEVELOPER).unwrap(),
    };
    let signed = Signature::from_slice(&header[64..])
        .is_ok_and(|signature| key.verify_prehash(&digest(image), &signature).is_ok());
    (good && signed).then(|| {
        let letters = header[12..20].iter().take_while(|byte| **byte != 0);
        let version: String = letters
            .map(|byte| {
                if (b' '..=b'~').contains(byte) {
                    *byte as char
                } else {
                    '?'
                }
            })
            .collect();
        let who = if official { "Official" } else { "Developer" };
        (who, version, forbids)
    })
}

/// A file that is good, or wrong in one or a few places, with or without the sums that belong to it.
fn a_file(input: &mut Input) -> Vec<u8> {
    static PROGRAM: LazyLock<Vec<u8>> = LazyLock::new(|| {
        let mut program: Vec<u8> = (0..0x4_8000u32)
            .map(|i| (i.wrapping_mul(i) >> 7) as u8)
            .collect();
        program[0x3f80..0x4000].fill(0);
        program
    });
    let mut header = Header::new(*b"3.0.0\0\0\0", OWN_DATE);
    let value = |input: &mut Input| match input.below(4) {
        0 => 1 << input.below(32),
        1 => input.word(),
        _ => input.below(8) as u32,
    };
    let mut vendor = false;
    match input.below(12) {
        0 => header.magic ^= value(input),
        1 => header.key = value(input),
        2 => header.flags = value(input),
        3 => header.devices = value(input),
        4 => header.version = input.array(),
        5 => header.date = input.array(),
        6 => {
            vendor = true;
            header.key = 1 + input.below(5) as u32;
            header.flags = input.below(4) as u32;
        }
        _ => {}
    }
    let mut image = image(
        &PROGRAM[..[0x4_0000, 0x4_0000, 0x4_0200, 0x4_8000][input.below(4)]],
        &header,
    );
    sign_as(vendor, &mut image);
    match input.below(12) {
        // Another length than the header says, or one that no image may have.
        0 => image.truncate(image.len() - input.half() as usize % 1025),
        1 => image.extend(vec![0; input.half() as usize % 1025]),
        2 => {
            let at = 0x3f80 + 24;
            image[at..at + 4].copy_from_slice(&value(input).to_le_bytes());
            sign_as(vendor, &mut image);
        }
        3 => {
            let at = if input.flag() {
                0x3f80 + input.below(128)
            } else {
                input.word() as usize % image.len()
            };
            image[at] ^= 1 << input.below(8);
        }
        4 => {
            // Signed as it is, with a length that is told right.
            image.truncate(image.len() - 512 * input.below(3) - input.below(2));
            let length = image.len() as u32;
            image[0x3f80 + 24..][..4].copy_from_slice(&length.to_le_bytes());
            sign_as(vendor, &mut image);
        }
        _ => {}
    }
    let place = if input.below(16) == 0 {
        value(input)
    } else {
        FLASH
    };
    let mut file = wrap_for(&image, place);
    let changes = input.below(8).saturating_sub(4);
    for _ in 0..changes {
        let at = match input.below(3) {
            0 => input.half() as usize % 293,
            1 => file.len() - 1 - input.below(16),
            _ => input.word() as usize % file.len(),
        };
        file[at] = input.byte();
    }
    match input.below(16) {
        0 => file.truncate(input.word() as usize % file.len()),
        1 => file.extend(input.bytes(20)),
        _ => {}
    }
    if input.flag() && file.len() > 4 {
        sum_again(&mut file);
    }
    file
}

/// The device around the updater.
struct Bench<'a> {
    disk: Disk,
    words: Vec<u32>,
    /// Of the words that are stored the one with this number is kept wrong.
    loses: Option<(usize, u32)>,
    stored: usize,
    rounds: usize,
    /// Which errors the boot program gives when it is asked about the PIN.
    error: Option<usize>,
    asked: usize,
    left: u32,
    blank: bool,
    pin: Vec<u8>,
    logged_in: bool,
    /// What was done, since the card was opened or the file was announced: pages and what came after them.
    pages: Vec<(Vec<u8>, Option<Event>)>,
    events: Script<'a>,
    installed: Option<Vec<u8>>,
    usb: bool,
    /// Over USB: the user has said yes to an image.
    wanted: bool,
}

/// What the user does.
struct Script<'a> {
    input: Input<'a>,
    /// What is still to come of something that takes several keys, last one first.
    next: Vec<Press>,
    left: usize,
}

impl Script<'_> {
    fn next(&mut self) -> Result<Event, Off> {
        if let Some(press) = self.next.pop() {
            return Ok(Event::Key(press));
        }
        if self.input.is_empty() || self.left == 0 {
            return Err(Off);
        }
        self.left -= 1;
        let choice = self.input.byte();
        let pin = |second: &'static [u8]| {
            let part = |digits: &'static [u8]| {
                digits
                    .iter()
                    .map(|digit| Press::Letter(*digit))
                    .chain([Press::Enter])
            };
            part(PIN[0]).chain(part(second)).collect::<Vec<_>>()
        };
        self.next = match choice % 16 {
            0..=3 => vec![Press::Enter],
            4 => pin(PIN[1]),
            5 => pin(b"7777"),
            // Everything that is asked for a good file.
            6 => [
                vec![Press::Enter, Press::Enter],
                pin(PIN[1]),
                vec![Press::Enter],
            ]
            .concat(),
            7 => [
                vec![Press::Enter, Press::Enter, Press::Enter],
                pin(PIN[1]),
                vec![Press::Enter],
            ]
            .concat(),
            8 => vec![Press::Cancel],
            9 => vec![Press::Up],
            10 | 11 => vec![Press::Down],
            12 => vec![Press::Delete],
            13 => return Ok(Event::Tick),
            _ => vec![Press::Letter(b' ' + self.input.byte() % 95)],
        };
        self.next.reverse();
        self.next()
    }
}

impl Bench<'_> {
    /// The page before the last `back` ones, as text, and whether Enter was the answer to it.
    fn page(&self, back: usize) -> (String, bool) {
        let Some((frame, answer)) = self.pages.iter().rev().nth(back) else {
            return (String::new(), false);
        };
        let seen = seen(frame);
        let text = format!("{}|{}|{}", seen.title, seen.rows.join("|"), seen.keys);
        (text, *answer == Some(Event::Key(Press::Enter)))
    }

    /// Whether the user has answered a page that begins so with Enter, since the last one of these.
    fn said_yes(&self, begins: &str) -> bool {
        (0..self.pages.len()).any(|back| {
            let (text, yes) = self.page(back);
            yes && text.starts_with(begins)
        })
    }

    fn boot(&mut self) -> Result<(), i32> {
        self.asked += 1;
        if self.error == Some(self.asked) {
            Err(-(self.asked as i32))
        } else {
            Ok(())
        }
    }
}

impl Panel for Bench<'_> {
    fn show(&mut self, frame: &Frame) {
        self.pages.push((frame.bytes().to_vec(), None));
    }
    fn wait(&mut self) -> Result<Event, Off> {
        assert!(self.disk.accesses < 3 * 4200, "too many blocks for one key");
        self.disk.accesses = 0;
        let event = self.events.next()?;
        // What does not change the page is no answer to it, as a key in a PIN is.
        self.pages.last_mut().expect("a page before a question").1 = Some(event);
        Ok(event)
    }
}

impl Blocks for Bench<'_> {
    fn block(&mut self, number: u32, bytes: &mut Block) -> Result<(), CardError> {
        self.disk.block(number, bytes)
    }
}

impl Machine for Bench<'_> {
    fn card(&mut self) -> Result<(), CardError> {
        self.pages.clear();
        // Each round reads the whole file, which takes long.
        self.rounds += 1;
        if self.rounds == 3 {
            self.events.left = self.events.left.min(20);
        }
        if self.rounds == 4 {
            self.events.left = 0;
            self.events.next.clear();
        }
        Ok(())
    }
    fn store(&mut self, place: u32, words: &[u32]) {
        let end = place + 4 * words.len() as u32;
        assert!(
            place.is_multiple_of(4) && place >= MEMORY.start && end <= MEMORY.end,
            "beside the memory"
        );
        for (i, word) in words.iter().enumerate() {
            let wrong = self
                .loses
                .filter(|(at, _)| *at == self.stored)
                .map_or(0, |(_, bits)| bits);
            self.words[(place - MEMORY.start) as usize / 4 + i] = word ^ wrong;
            self.stored += 1;
        }
    }
    fn load(&mut self, place: u32, words: &mut [u32]) {
        assert!(
            place.is_multiple_of(4) && place >= MEMORY.start,
            "beside the memory"
        );
        words.copy_from_slice(&self.words[(place - MEMORY.start) as usize / 4..][..words.len()]);
    }
    fn pin(&mut self) -> Result<Pin, i32> {
        self.boot()?;
        Ok(Pin {
            left: self.left,
            blank: self.blank,
        })
    }
    fn login(&mut self, pin: &[u8; 32], length: usize) -> Result<bool, i32> {
        assert!(!self.blank && pin[length..].iter().all(|byte| *byte == 0));
        if self.left < 8 {
            // Only the pages of the device can ask, and never the computer.
            assert!(!self.usb, "one of the last attempts over the cable");
            assert!(
                self.said_yes("Few attempts left"),
                "one of the last attempts without a question"
            );
        }
        self.pages
            .retain(|(_, answer)| *answer == Some(Event::Key(Press::Enter)));
        // The next attempt needs a question of its own.
        let few = |frame: &[u8]| seen(frame).title == "Few attempts left";
        self.pages.retain(|(frame, _)| !few(frame));
        self.boot()?;
        if self.left == 0 {
            return Err(-1);
        }
        self.logged_in = pin[..length] == self.pin;
        self.left = if self.logged_in { 13 } else { self.left - 1 };
        Ok(self.logged_in)
    }
    fn set_first(&mut self, pin: &[u8; 32], length: usize) -> Result<(), i32> {
        assert!(
            self.blank && self.said_yes("No PIN yet"),
            "a PIN that nobody wanted"
        );
        self.boot()?;
        self.pin = pin[..length].to_vec();
        self.blank = false;
        Ok(())
    }
    fn install(&mut self, start: u32, length: u32) -> i32 {
        assert!(self.logged_in, "an installation without the PIN");
        assert!(start == MEMORY.start && length <= MEMORY.end - MEMORY.start);
        let words = &self.words[..length as usize / 4];
        let image: Vec<u8> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        let (who, version, forbids) = version(&image).expect("a bad image was to be installed");
        if self.usb {
            assert!(self.wanted, "an installation that nobody wanted");
        } else {
            let is_it = format!("Version {version}");
            let row = is_it.trim_end();
            assert!(
                self.said_yes(&format!("{who} firmware|{row}|")),
                "nobody has seen this image"
            );
            assert!(
                !forbids || self.said_yes("No way back"),
                "nobody was warned"
            );
            let (text, yes) = self.page(1);
            assert!(
                yes && text.starts_with(&format!("Install this now?|{row}|")),
                "nobody was asked: {text}"
            );
        }
        self.installed = Some(image);
        -104
    }
    fn forget(&mut self) {
        self.logged_in = false;
    }
}

thread_local! {
    static WORDS: RefCell<Vec<u32>> = RefCell::new(vec![0xdead_beef; MEMORY.len() / 4]);
}

pub fn run(bytes: &[u8]) {
    let mut input = Input::new(bytes);
    let usb = input.below(4) == 0;
    let file = a_file(&mut input);
    let good = unwrapped(&file).filter(|image| version(image).is_some());
    let mut bench = Bench {
        disk: Disk::new(&FORMATTED[input.below(FORMATTED.len())]),
        words: WORDS.take(),
        loses: (input.below(4) == 0).then(|| (input.half() as usize, 1 << input.below(32))),
        stored: 0,
        rounds: 0,
        error: (input.below(8) == 0).then(|| input.below(6)),
        asked: 0,
        left: [13, 13, 9, 8, 7, 3, 1, 0][input.below(8)],
        blank: !usb && input.below(8) == 0,
        pin: PIN.join(&b'-'),
        logged_in: false,
        pages: vec![],
        events: Script {
            input: Input::new(&[]),
            next: vec![],
            left: 200,
        },
        installed: None,
        usb,
        wanted: false,
    };
    if usb {
        over_usb(&mut bench, input, &file, good);
    } else {
        from_card(&mut bench, input, &file, good);
    }
    WORDS.set(std::mem::take(&mut bench.words));
}

fn from_card<'a>(bench: &mut Bench<'a>, mut input: Input<'a>, file: &[u8], good: Option<&[u8]>) {
    if input.flag() {
        change(&mut bench.disk, &mut input);
    }
    let there = {
        let library = bench.disk.library();
        let root = library.root_dir();
        let made = root
            .create_file("Image.dfu")
            .and_then(|mut new| new.write_all(file));
        made.is_ok()
    };
    let calm = input.flag();
    if !calm {
        for _ in 0..input.below(6) {
            bench.disk.damage(&mut input);
        }
        match input.below(4) {
            0 => {
                let mut other = Disk::new(&FORMATTED[input.below(FORMATTED.len())]);
                change(&mut other, &mut input);
                bench.disk.swap = Some((input.half() as usize % 1500, Box::new(other)));
            }
            1 => {
                let at = input.half() as usize % 1500;
                bench.disk.fails = at..at + input.below(20);
                let errors = [Broken, Missing, Strange, Locked];
                bench.disk.error = errors[input.below(4)];
            }
            _ => {}
        }
    }
    let files: Vec<_> = names(&bench.disk)
        .into_values()
        .filter(|name| is_firmware(name))
        .collect();
    // Straight to the file, and all that it asks for, if nothing is in the way.
    let straight = calm && there && bench.loses.is_none() && bench.error.is_none() && input.flag();
    let ways = [Reason::Asked, Reason::Held, Reason::Unfinished];
    let reason = ways[if straight { 0 } else { input.below(3) }];
    bench.events.input = if straight { Input::new(&[]) } else { input };
    if straight {
        let place = files.iter().position(|name| name == "Image.dfu").unwrap();
        let warned = good.and_then(version).is_some_and(|(.., forbids)| forbids);
        bench.events.next = the_way(place, warned, bench.blank, bench.left < 8);
    }
    let first = (reason == Reason::Asked && !files.is_empty() && calm).then_some(files.len());
    let mut frame = Frame::new();
    let way = update(bench, &mut frame, &WithVendor, Model::Q, &OWN_DATE, reason);
    if let (Some(count), Way::Off, true) = (first, way, bench.pages.len() == 1) {
        // Nothing but the first page was ever shown.
        let (text, _) = bench.page(0);
        assert!(
            text.contains(&format!("|File 1 of {count}|")),
            "{count} files, but {text}"
        );
    }
    if straight && bench.left != 0 {
        assert!(
            bench.installed.as_deref() == good,
            "good: {}, {:?}",
            good.is_some(),
            bench.page(0)
        );
    }
}

/// By the names alone, as another program sees them.
fn is_firmware(name: &str) -> bool {
    (5..=63).contains(&name.len()) && name.to_ascii_lowercase().ends_with(".dfu")
}

fn the_way(place: usize, warned: bool, blank: bool, few: bool) -> Vec<Press> {
    let part = |digits: &'static [u8]| {
        digits
            .iter()
            .map(|digit| Press::Letter(*digit))
            .chain([Press::Enter])
    };
    let pin = || part(PIN[0]).chain(part(PIN[1]));
    let mut keys = vec![Press::Down; place];
    keys.extend(vec![Press::Enter; 2 + warned as usize]);
    if blank {
        keys.push(Press::Enter);
        keys.extend(pin().chain(pin()));
    }
    if few {
        keys.push(Press::Enter);
    }
    keys.extend(pin().chain([Press::Enter]));
    keys.reverse();
    keys
}

/// The computer's own program at one end of a bad wire, and the device at the other.
struct Wire<'a, 'b> {
    bench: &'a mut Bench<'b>,
    session: Session,
    answers: std::collections::VecDeque<Report>,
    /// What happens to the report with this number.
    troubles: Vec<(usize, u8, Report)>,
    sent: usize,
    silent: bool,
}

impl Wire<'_, '_> {
    fn give(&mut self, report: &Report) {
        match report[0] {
            b'O' | b'H' => self.bench.wanted = self.bench.wanted && report[0] == b'H',
            b'A' => self.bench.wanted = true,
            _ => {}
        }
        let few = self.bench.left < 8;
        let answer = self.session.answer(self.bench, &WithVendor, report);
        let refused = answer.is_some_and(|answer| answer[1] != 0);
        assert!(refused || report[0] != b'F', "F over the cable");
        assert!(
            refused || !few || !matches!(report[0], b'A' | b'P'),
            "the computer may go on with few attempts left"
        );
        self.answers.extend(answer);
    }
}

impl Plug for Wire<'_, '_> {
    fn send(&mut self, report: &Report) -> Result<(), String> {
        self.sent += 1;
        let trouble = self
            .troubles
            .iter()
            .find(|(at, ..)| *at == self.sent)
            .copied();
        match trouble {
            None => self.give(report),
            Some((_, 0, _)) => {}
            Some((_, 1, _)) => {
                self.give(report);
                self.give(report);
            }
            Some((_, 2, bits)) => {
                let changed: Report = std::array::from_fn(|i| report[i] ^ bits[i]);
                self.give(&changed);
            }
            Some((_, _, other)) => {
                self.give(&other);
                self.give(report);
            }
        }
        Ok(())
    }
    fn receive(&mut self) -> Result<Report, String> {
        let answer = self.answers.pop_front();
        self.silent = answer.is_none();
        answer.ok_or("silence".into())
    }
    fn again(&mut self) -> Result<(), String> {
        Err("it was the updater".into())
    }
}

struct Computer<'a>(Input<'a>);

impl User for Computer<'_> {
    fn agrees(&mut self, _: &str) -> bool {
        self.0.is_empty() || self.0.below(8) != 0
    }
    fn pin(&mut self) -> Option<[Vec<u8>; 2]> {
        let second = match self.0.below(4) {
            1 => self.0.bytes(5),
            _ => PIN[1],
        };
        Some([PIN[0].to_vec(), second.to_vec()])
    }
}

fn over_usb(bench: &mut Bench, mut input: Input, file: &[u8], good: Option<&[u8]>) {
    let count = input.below(4);
    let reports = file.len() / 62 + 8;
    let troubles = (0..count).map(|_| {
        // Most of the reports are pieces of the file, and the others come first and last.
        let at = if input.flag() {
            input.below(4)
        } else {
            reports.saturating_sub(input.below(12))
        };
        let at = if input.below(4) == 0 {
            input.half() as usize % reports
        } else {
            at
        };
        let mut other: Report = [0; REPORT];
        let length = 1 + input.below(16);
        let bytes = input.bytes(length);
        other[..bytes.len()].copy_from_slice(bytes);
        if input.flag() {
            other[0] = b"HODEAFPI"[other[0] as usize % 8];
        }
        (at, input.byte() % 4, other)
    });
    let troubles: Vec<_> = troubles.collect();
    let calm = troubles.is_empty();
    let straight = calm && bench.loses.is_none() && bench.error.is_none();
    // The last attempts are only for the pages of the device.
    let good = good.filter(|_| bench.left >= 8);
    let mut wire = Wire {
        bench,
        session: Session::new(Model::Q),
        answers: Default::default(),
        troubles,
        sent: 0,
        silent: false,
    };
    let straight = straight && input.is_empty();
    let mut computer = Computer(input);
    let result = send(&mut wire, &mut computer, file);
    // The boot program of this model always gives a number, so only a bad wire is silent in the end.
    assert!(result.is_err() || wire.silent && !calm, "not installed");
    // A dishonest computer goes on where the honest one has stopped.
    while !computer.0.is_empty() {
        let mut report: Report = [0; REPORT];
        report[0] = b"HOEAFPIP"[computer.0.below(8)];
        report[1] = 2;
        report[2..4].copy_from_slice(PIN[0]);
        report[8] = 4;
        report[9..13].copy_from_slice(if computer.0.flag() { b"7777" } else { PIN[1] });
        wire.give(&report);
    }
    if straight {
        assert!(
            bench.installed.as_deref() == good,
            "good: {}, {result:?}",
            good.is_some()
        );
    }
}
const _: () = assert!(BLOCK == 512);
