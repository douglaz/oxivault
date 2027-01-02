//! The whole program on each of its four faces, the keys of a Coldcard Q or Mk4, the glass of the Specter board and
//! the three buttons of a Maix Cube: words, passphrases, menus, files from a card and from QR codes, locks, and
//! power cuts at any moment.
//!
//! [`Log`] holds the rules. Whatever leaves the device as signed must be the file that was read last, with
//! signatures, and the user must have seen every page that a second reading of this file asks for, and have
//! approved at the last one. The same is true of the list of a shared wallet, before the wallet opens.

use crate::card::{everything, names};
use crate::codes::Parts;
use crate::disk::{Disk, FORMATTED};
use crate::input::Input;
use crate::look::{on_cube, on_mk4, on_q, Look};
use crate::payment::{build_long, check_signed, join, judge, pages, split, Map, Page};
use crate::reader::QR_CODE;
use crate::shared::{a_list, List, MAGIC};
use crate::wallet::{PASSPHRASE, WALLET, WORDS, WORDS_CODE};
use bitcoin::hashes::{sha256, Hash};
use miniz_oxide::deflate::compress_to_vec;
use miniz_oxide::inflate::decompress_to_vec_with_limit;
use oxivault_signer_buttons::Cube;
use oxivault_signer_card::{file_error, list, read, save};
use oxivault_signer_core as core;
use oxivault_signer_core::{Curve, Joiner, Key, Refusal, Signature, Splitter, WalletKey};
use oxivault_signer_files::{Blocks, CardError::*, Volume};
use oxivault_signer_screen::{
    matches, oled, run as program, run_mk4, run_with_keys, AddressKey, AddressPage, Choice,
    CodePart, Color, Device, Event, Face, File, FileError, Files, Frame, Heard, Memory, Name,
    NumberFor, Off, Painter, Panel, Passphrase, Press, Progress, ReviewAction, Screen, Secret,
    Size, Then, Throws, Unpacker, Words, LARGEST, LONGEST, WALLET_FILE,
};
use oxivault_signer_touch::{self as touch, Area, Fingers, Glass, Touch, HEIGHT, WIDTH};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, VecDeque};
use std::io::Write;
use std::rc::Rc;

/// The firmware feeds the watchdog only so often until the program looks at the user again.
const PORTIONS: u32 = 400_000;
const OPERATION: u32 = 100;

struct Food(Cell<u32>);

impl Food {
    fn earned(&self, portions: u32) {
        let left = self.0.get().checked_sub(portions);
        self.0
            .set(left.expect("the watchdog would start the device again"));
    }
}

/// The curve library, whose work feeds the watchdog.
struct Working<'a>(&'a Food);

impl Curve for Working<'_> {
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]> {
        self.0.earned(OPERATION);
        WALLET.curve.public_key(secret)
    }
    fn tweak_public(&self, key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]> {
        self.0.earned(OPERATION);
        WALLET.curve.tweak_public(key, tweak)
    }
    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]> {
        WALLET.curve.negate(secret)
    }
    fn add(&self, secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        WALLET.curve.add(secret, tweak)
    }
    fn sign(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        self.0.earned(OPERATION);
        WALLET.curve.sign(secret, digest)
    }
    fn verify(&self, public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        self.0.earned(OPERATION);
        WALLET.curve.verify(public_key, digest, signature)
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        self.0.earned(OPERATION);
        WALLET.curve.sign_schnorr(secret, digest)
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        self.0.earned(OPERATION);
        WALLET.curve.verify_schnorr(key, digest, signature)
    }
}

// ---- What the user does ----

/// An input whose first byte is this or more is about a shared wallet.
const SHARED: u8 = 0xe0;

#[derive(Clone, Copy, PartialEq)]
enum Board {
    Q,
    Specter,
    Mk4,
    Cube,
}

impl Board {
    fn of(byte: u8) -> Self {
        match byte {
            0xc0..=0xcf => Board::Mk4,
            0xd0..=0xdf => Board::Cube,
            SHARED.. => [Board::Q, Board::Specter, Board::Mk4, Board::Cube][usize::from(byte & 3)],
            _ if byte & 1 == 1 => Board::Specter,
            _ => Board::Q,
        }
    }

    /// How many pages of data the payment has besides that is the first one in the list. With its other pages, the
    /// numbers of its pages get their third and their fourth digit somewhere here.
    fn data_pages(byte: u8) -> usize {
        let i = match byte {
            0xa0..=0xaf => byte >> 1,
            0xc8..=0xcf | 0xd8..=0xdf => byte,
            // For one in eight.
            0xf8..=0xfb => 1,
            _ => return 0,
        };
        [2, 95, 110, 400, 994, 997, 1010, 2100][usize::from(i & 7)]
    }

    /// The script is for the keys of the Q. This is what a hand presses on this board instead.
    fn press(self, press: Press) -> Press {
        match (self, press) {
            (Board::Q | Board::Specter, _) => press,
            (_, Press::Enter) => Press::Enter,
            (Board::Mk4, Press::Up) => Press::Letter(b'5'),
            (Board::Mk4, Press::Down) => Press::Letter(b'8'),
            (Board::Mk4, Press::Left) => Press::Letter(b'7'),
            (Board::Mk4, Press::Right) => Press::Letter(b'9'),
            (Board::Mk4, Press::Cancel | Press::Delete) => Press::Cancel,
            (Board::Mk4, Press::Letter(b'0'..=b'9')) => press,
            (Board::Mk4, Press::Letter(b'y')) => Press::Letter(b'3'),
            (Board::Mk4, Press::Letter(b'i')) => Press::Letter(b'0'),
            (Board::Mk4, Press::Letter(b'q')) => Press::Enter,
            (Board::Mk4, Press::Letter(other)) => Press::Letter(b'0' + other % 10),
            (Board::Cube, Press::Down | Press::Right) => Press::Down,
            (Board::Cube, Press::Up | Press::Left | Press::Cancel | Press::Delete) => Press::Up,
            (Board::Cube, Press::Letter(other)) => {
                [Press::Up, Press::Down, Press::Enter][other as usize % 3]
            }
        }
    }
}

#[derive(Clone)]
enum Step {
    Key(Press),
    Tap(usize, usize),
    /// Fingers that are not a tap.
    Feel(Vec<Fingers>),
    /// The next pages of a review until the last one.
    ReadAll(usize),
    /// Down or Up until this is marked, and Enter. Nothing if it is not there: the mark stays where it was, or is back
    /// at the first one.
    Take {
        label: String,
        first: Option<String>,
        before: Option<String>,
    },
    /// So many quarters of a second.
    Ticks(u32),
    Scan(Vec<u8>),
    Unreadable,
    /// The next page must have this title and, for a backup page, these numbered words.
    Expect(String, Vec<String>),
}

struct Script<'a> {
    input: Input<'a>,
    next: VecDeque<Step>,
    left: usize,
    board: Board,
    touch: bool,
    /// The codes of each payment file.
    series: Vec<Vec<Vec<u8>>>,
    /// The lists and saved approvals on the card, in the order of their names. None without a shared wallet.
    wallets: Vec<Vec<u8>>,
}

/// More than the review of any file here has.
const MOST_PAGES: usize = 3500;

const GAP: usize = 8;
const HIGH: usize = 84;
const LAST: usize = HEIGHT - 8 - HIGH;

/// The middle of area `i` of `count` in a row across the glass.
fn beside(i: usize, count: usize, y: usize, height: usize) -> Step {
    let area = Area::beside(i, count, y, height);
    Step::Tap(area.x + area.width / 2, area.y + area.height / 2)
}

fn take(label: &str) -> Step {
    Step::Take {
        label: label.into(),
        first: None,
        before: None,
    }
}

impl Script<'_> {
    fn go_on(&self) -> Vec<Step> {
        vec![if self.touch {
            beside(0, 1, LAST, HIGH)
        } else {
            Step::Key(Press::Enter)
        }]
    }

    fn row(&self, i: usize) -> Vec<Step> {
        if self.touch {
            return vec![beside(0, 1, 72 + GAP + i * (HIGH + 3 * GAP), HIGH)];
        }
        let mut keys = vec![Step::Key(Press::Down); i];
        keys.push(Step::Key(Press::Enter));
        keys
    }

    /// A row of a menu with more than six rows, which stand closer together on the glass.
    fn close_row(&self, i: usize) -> Vec<Step> {
        if self.touch {
            return vec![beside(0, 1, 72 + GAP + i * (HIGH + GAP / 2), HIGH)];
        }
        self.row(i)
    }

    /// Where a row of a menu is that has one for the scanner and maybe one for the update. Not every board has these.
    fn entry(&self, i: usize, scanner: usize, update: usize) -> usize {
        let no_scanner = self.board == Board::Mk4 && i > scanner;
        let no_update = matches!(self.board, Board::Specter | Board::Cube) && i > update;
        i - usize::from(no_scanner) - usize::from(no_update)
    }

    /// A row of the menu of an open wallet.
    fn home(&self, i: usize) -> Vec<Step> {
        self.close_row(self.entry(i, 1, 5))
    }

    /// Opens a list or a saved approval from the menu of the shared wallets. What the signer has saved comes behind
    /// the files that were there.
    fn open(&mut self) -> Vec<Step> {
        let i = [0, 1, 2, 3, 3, 0, 1, 1][self.input.below(8)];
        let file = self.wallets.get(i);
        let saved = file.is_none_or(|file| List::saved(file).is_some());
        let before = match file {
            // The full list, although the code is wrong.
            Some(file) if !saved && file.starts_with(MAGIC) => self.row(0),
            // This page has no room for the choice.
            _ if saved && self.board == Board::Cube => vec![Step::Key(Press::Enter)],
            _ => vec![],
        };
        let by_code = self.board != Board::Mk4 && self.input.below(4) == 1;
        let from = match file {
            Some(file) if by_code => [self.row(1), vec![Step::Scan(file.clone())]],
            _ => [self.row(0), self.file(i)],
        };
        [from.concat(), before, self.sign()].concat()
    }

    /// The Cube asks before it forgets the words.
    fn sure(&self) -> Vec<Step> {
        match self.board {
            Board::Cube => vec![Step::Key(Press::Down), Step::Key(Press::Enter)],
            _ => vec![],
        }
    }

    /// The button that leads on from a page with words or with a part of their code.
    fn turn(&self, press: Press) -> Step {
        match self.touch {
            true => beside(2, 3, LAST, HIGH),
            false => Step::Key(press),
        }
    }

    /// The words of the wallet as a code, or as the other kind of code, which only the Cube takes.
    fn words_code(&mut self) -> Step {
        let small = self.input.below(4) == 1;
        Step::Scan(if small {
            bip39::Mnemonic::parse(WORDS).unwrap().to_entropy()
        } else {
            WORDS_CODE.to_vec()
        })
    }

    /// What there is to do with an open shared wallet, or nothing if this choice is for something else.
    fn choose_shared(&mut self, choice: usize) -> Option<Vec<Step>> {
        if self.wallets.is_empty() {
            return None;
        }
        let row = |script: &Self, i| script.close_row(script.entry(i, 3, 6));
        Some(match choice {
            // Sign, save, and back to the wallet.
            9..=11 => {
                let by_code = choice == 11 && self.board != Board::Mk4;
                let from = if by_code {
                    let series = self.series[self.input.below(self.series.len())].clone();
                    [row(self, 3), series.into_iter().map(Step::Scan).collect()]
                } else {
                    let file = self.input.below(3);
                    [row(self, 2), self.file(file)]
                };
                let save = [
                    self.sign(),
                    self.row(0),
                    self.go_on(),
                    self.row(self.entry(2, 1, 9)),
                ];
                [from.concat(), save.concat()].concat()
            }
            12 => {
                let name = &PASSPHRASE[..1 + self.input.below(6)];
                [row(self, 0), self.enter_passphrase(name), self.go_on()].concat()
            }
            13 => {
                let next = match self.touch {
                    true => beside(2, 3, LAST - HIGH - GAP, HIGH),
                    false => Step::Key(Press::Down),
                };
                let mut steps = [row(self, 1), vec![next; self.input.below(3)]].concat();
                steps.extend(match self.board {
                    Board::Cube => vec![Step::Key(Press::Enter), take("Back to the wallet")],
                    Board::Specter => vec![beside(0, 2, LAST, HIGH)],
                    _ => vec![Step::Key(Press::Cancel)],
                });
                steps
            }
            // Another one, or the same.
            22 => [row(self, 4), self.open()].concat(),
            // The words again, and then the list or its saved approval.
            0 => {
                let forget = [row(self, 5), self.sure(), self.unlock(), self.home(7)].concat();
                [forget, self.open()].concat()
            }
            _ => return None,
        })
    }

    fn file(&self, i: usize) -> Vec<Step> {
        if self.touch {
            vec![beside(0, 1, 72 + i * (112 + GAP), 112)]
        } else {
            self.row(i)
        }
    }

    fn cancel(&self) -> Vec<Step> {
        // In most places it is at the left, and in a review in the middle.
        if self.touch {
            vec![beside(0, 3, LAST, HIGH)]
        } else {
            vec![Step::Key(Press::Cancel)]
        }
    }

    fn sign(&self) -> Vec<Step> {
        if self.board == Board::Cube {
            let four = [Press::Up, Press::Enter, Press::Down, Press::Enter].map(Step::Key);
            return [vec![Step::ReadAll(MOST_PAGES)], four.to_vec()].concat();
        }
        let last = if self.touch {
            Step::Tap(158, 550)
        } else {
            Step::Key(Press::Letter(b'y'))
        };
        vec![Step::ReadAll(MOST_PAGES), last]
    }

    fn unlock(&self) -> Vec<Step> {
        let mut steps = [self.go_on(), self.row(0)].concat();
        steps.extend(self.enter_sentence(WORDS.split(' ')));
        steps.extend(self.enter_passphrase(PASSPHRASE));
        steps
    }

    /// Capital letters, or nothing.
    fn enter_passphrase(&self, passphrase: &str) -> Vec<Step> {
        let letters = passphrase.chars().map(String::from);
        let mut steps = vec![];
        match self.board {
            Board::Mk4 => {
                for letter in letters {
                    // This key goes to the capital letters.
                    steps.push(Step::Key(Press::Letter(b'2')));
                    steps.push(take(&letter));
                }
                steps.push(Step::Key(Press::Letter(b'0')));
                steps.push(Step::Key(Press::Enter));
                return steps;
            }
            Board::Cube => {
                if !passphrase.is_empty() {
                    steps.push(take("Capital letters"));
                    steps.extend(letters.map(|letter| take(&letter)));
                    steps.push(take("Other letters"));
                }
                steps.push(take("Go on"));
                steps.push(Step::Key(Press::Enter));
                return steps;
            }
            _ => {}
        }
        if self.touch && !passphrase.is_empty() {
            steps.push(beside(1, 4, LAST - HIGH - GAP, HIGH));
        }
        for letter in passphrase.bytes() {
            let i = letter.wrapping_sub(b'A') as usize;
            steps.push(match self.touch {
                true => beside(i % 6, 6, 276 + i / 6 * (60 + GAP), 60),
                false => Step::Key(Press::Letter(letter)),
            });
        }
        steps.push(if self.touch {
            beside(3, 4, LAST, HIGH)
        } else {
            Step::Key(Press::Enter)
        });
        steps
    }

    fn enter_sentence<'a>(&self, words: impl Iterator<Item = &'a str>) -> Vec<Step> {
        let mut steps = Vec::new();
        match self.board {
            Board::Mk4 => {
                for word in words {
                    let key = |letter| b"22233344455566677778889999"[usize::from(letter - b'a')];
                    steps.extend(word.bytes().map(|b| Step::Key(Press::Letter(key(b)))));
                    steps.push(Step::Key(Press::Enter));
                    steps.push(take(word));
                }
                steps.push(Step::Key(Press::Letter(b'0')));
                return steps;
            }
            Board::Cube => {
                for word in words {
                    // Letter by letter, until the few words that are left have a page.
                    let many = |typed: &usize| matches(&word.as_bytes()[..*typed]).1 > 10;
                    for typed in (0..word.len()).take_while(many) {
                        steps.push(take(&word[typed..=typed]));
                    }
                    steps.push(take(word));
                }
                steps.push(take("These are all words"));
                return steps;
            }
            _ => {}
        }
        for word in words {
            for letter in word.bytes().take(4) {
                let i = (letter - b'a') as usize;
                steps.push(match self.touch {
                    true => beside(i % 6, 6, 304 + i / 6 * (72 + GAP), 72),
                    false => Step::Key(Press::Letter(letter)),
                });
            }
            // The first of the words that fit.
            steps.push(if self.touch {
                beside(0, 3, 120, HIGH)
            } else {
                Step::Key(Press::Enter)
            });
        }
        steps.push(if self.touch {
            beside(0, 1, 120 + HIGH + GAP, HIGH)
        } else {
            Step::Key(Press::Enter)
        });
        steps
    }

    fn number(&self, digits: &[u8]) -> Vec<Step> {
        if self.board == Board::Cube {
            let digit = |byte: &u8| match byte % 32 {
                31 => take("Delete"),
                _ => take(&(byte % 10).to_string()),
            };
            return digits.iter().map(digit).chain([take("Go on")]).collect();
        }
        let digit = |byte: &u8| {
            // Now and then the last digit goes again.
            if byte % 32 == 31 {
                return if self.touch {
                    beside(1, 3, LAST, HIGH)
                } else {
                    Step::Key(Press::Delete)
                };
            }
            let digit = byte % 10;
            let place = if digit == 0 { 10 } else { digit as usize - 1 };
            match self.touch {
                true => beside(place % 3, 3, 336 + place / 3 * (HIGH + GAP), HIGH),
                false => Step::Key(Press::Letter(b'0' + digit)),
            }
        };
        let done = if self.touch {
            beside(2, 3, LAST, HIGH)
        } else {
            Step::Key(Press::Enter)
        };
        digits.iter().map(digit).chain([done]).collect()
    }

    /// One or several steps that belong together. Nothing means that the power goes.
    fn choose(&mut self) -> Option<Vec<Step>> {
        if self.input.is_empty() || self.left == 0 {
            return None;
        }
        self.left -= 1;
        let choice = self.input.below(24);
        if let Some(steps) = self.choose_shared(choice) {
            return Some(steps);
        }
        let small = |input: &mut Input| input.below(6);
        Some(match choice {
            0 => self.unlock(),
            1 => {
                // Something is not as it should be.
                let mut steps = self.unlock();
                let at = self.input.below(steps.len());
                match self.input.below(4) {
                    0 => drop(steps.remove(at)),
                    3 => {
                        // The buttons at the bottom, for words and for the passphrase.
                        let (i, count) = (self.input.below(4), 3 + self.input.below(2));
                        let step = match self.touch {
                            true => beside(i % count, count, LAST, HIGH),
                            false => Step::Key(Press::Delete),
                        };
                        for _ in 0..1 + self.input.below(4) {
                            steps.insert(at, step.clone());
                        }
                    }
                    1 => steps.insert(at, steps[at].clone()),
                    _ => steps.truncate(at),
                }
                steps
            }
            2 => {
                let row = small(&mut self.input);
                if self.touch && row == 5 {
                    // The buttons below a series of codes.
                    vec![beside(self.input.below(3), 3, LAST - HIGH - GAP, HIGH)]
                } else {
                    self.row(row)
                }
            }
            3 => {
                let file = small(&mut self.input);
                self.file(file)
            }
            4 => vec![Step::ReadAll(MOST_PAGES)],
            5 => vec![if self.touch {
                beside(2, 3, LAST, HIGH)
            } else {
                Step::Key(Press::Right)
            }],
            6 => vec![if self.touch {
                beside(0, 3, LAST, HIGH)
            } else {
                Step::Key(Press::Left)
            }],
            7 => self.sign(),
            8 => self.cancel(),
            11 | 12 if self.board != Board::Mk4 => {
                let series = self.series[self.input.below(self.series.len())].clone();
                let output = small(&mut self.input) / 2;
                let codes = series.into_iter().map(Step::Scan).collect();
                [
                    self.row(1),
                    codes,
                    self.sign(),
                    self.row(output),
                    self.go_on(),
                ]
                .concat()
            }
            9..=12 => {
                // A file from the card, all the way. The signed one goes to the card.
                let file = small(&mut self.input);
                [
                    self.row(0),
                    self.file(file),
                    self.sign(),
                    self.row(0),
                    self.go_on(),
                ]
                .concat()
            }
            13 => {
                let kind = self.input.below(2);
                let length = self.input.below(12);
                let digits = self.input.bytes(length);
                let digits = self.number(digits);
                [
                    self.home(2),
                    self.row(kind),
                    digits,
                    self.row(0),
                    self.go_on(),
                    self.home(2),
                ]
                .concat()
            }
            14 => {
                const KEYS: [Press; 8] = [
                    Press::Enter,
                    Press::Delete,
                    Press::Cancel,
                    Press::Up,
                    Press::Down,
                    Press::Left,
                    Press::Right,
                    Press::Letter(b'Y'),
                ];
                vec![match self.touch {
                    true => Step::Tap(
                        self.input.half() as usize % WIDTH,
                        self.input.half() as usize % HEIGHT,
                    ),
                    false => Step::Key(KEYS[self.input.below(8)]),
                }]
            }
            15 => {
                let length = 1 + self.input.below(8);
                let letters = self.input.bytes(length);
                letters
                    .iter()
                    .map(|byte| Step::Key(Press::Letter(b' ' + byte % 95)))
                    .collect()
            }
            16 => vec![Step::Ticks(
                [1, 7, LONGEST - 1, LONGEST, LONGEST + 1][self.input.below(5)],
            )],
            17 => {
                // One code of any series, changed or not.
                let series = &self.series[self.input.below(self.series.len())];
                let mut code = series[self.input.below(series.len())].clone();
                if self.input.flag() {
                    let at = self.input.below(code.len());
                    code[at] = b' ' + self.input.byte() % 95;
                }
                vec![Step::Scan(code)]
            }
            18 => {
                let length = self.input.byte() as usize;
                let text = self.input.bytes(length);
                vec![Step::Scan(
                    text.iter().map(|byte| b' ' + byte % 95).collect(),
                )]
            }
            19 => vec![Step::Unreadable],
            20 => return None,
            // The words as a code, where they belong and where a payment does, and the check of a backup.
            23 if self.board != Board::Mk4 && self.input.below(4) == 1 => {
                let code = vec![self.words_code()];
                match self.input.below(3) {
                    0 => [self.row(1), code, self.go_on()].concat(),
                    1 => [
                        self.home(8),
                        self.row(1),
                        code,
                        self.enter_passphrase(PASSPHRASE),
                        self.go_on(),
                    ]
                    .concat(),
                    _ => [
                        self.home(4),
                        self.sure(),
                        self.go_on(),
                        self.row(1),
                        code,
                        vec![self.turn(Press::Enter); 3],
                        self.enter_passphrase(PASSPHRASE),
                    ]
                    .concat(),
                }
            }
            23 if self.input.below(8) == 1 => {
                let other = self.input.below(2);
                [
                    self.home(8),
                    self.row(0),
                    self.enter_sentence(WORDS.split(' ')),
                    self.enter_passphrase(&PASSPHRASE[other..]),
                    self.go_on(),
                ]
                .concat()
            }
            21 => {
                // One or two fingers that go from one place to another, or anything.
                let read = self.input.flag();
                let mut place = || match self.input.below(5) {
                    0 => Fingers::One(158, 550),
                    1 => Fingers::One(158, 480),
                    2 => Fingers::One(400, LAST + 40),
                    3 => Fingers::More,
                    _ => Fingers::One(
                        self.input.half() as usize % WIDTH,
                        self.input.half() as usize % HEIGHT,
                    ),
                };
                let (from, to) = (place(), place());
                let mut feel = vec![Fingers::None, Fingers::None, from];
                if self.input.flag() {
                    feel.push(Fingers::None);
                }
                feel.extend([to, Fingers::None, Fingers::None]);
                feel.truncate(7 - self.input.below(4));
                [
                    vec![Step::ReadAll(MOST_PAGES); read as usize],
                    vec![Step::Feel(feel)],
                ]
                .concat()
            }
            22 if self.input.flag() => self.home(4),
            22 if self.board == Board::Cube => {
                let kind = self.input.below(2);
                [
                    self.home(3),
                    self.row(kind),
                    self.number(&[]),
                    vec![Step::Key(Press::Down), Step::Key(Press::Enter)],
                    vec![take("Type the number")],
                    self.number(&[1, 9]),
                    self.go_on(),
                    vec![take("Show the QR code")],
                    self.go_on(),
                    self.go_on(),
                    vec![take("Back to the wallet")],
                ]
                .concat()
            }
            22 => {
                let kind = self.input.below(2);
                let key = |press, place, count, y| {
                    if self.touch {
                        beside(place, count, y, HIGH)
                    } else {
                        Step::Key(press)
                    }
                };
                [
                    self.home(3),
                    self.row(kind),
                    self.number(&[]),
                    vec![
                        key(Press::Right, 2, 3, LAST - HIGH - GAP),
                        key(Press::Letter(b'i'), 1, 3, LAST - HIGH - GAP),
                    ],
                    self.number(&[1, 9]),
                    vec![
                        key(Press::Letter(b'q'), 1, 2, LAST),
                        key(Press::Enter, 0, 1, LAST),
                        key(Press::Cancel, 0, 2, LAST),
                    ],
                ]
                .concat()
            }
            _ => self.go_on(),
        })
    }
}

// ---- The rules ----

#[derive(Default)]
struct Log {
    /// What the program was given last, from the card or from codes.
    source: Option<Vec<Map>>,
    /// The same, if it was a list or a saved approval.
    wallet_file: Option<Vec<u8>>,
    /// The list of the shared wallet that is open.
    open: Option<Rc<List>>,
    /// The memory for payment files has had one since the last wallet was closed.
    used: bool,
    /// What the glass has felt since the last page of a review came.
    felt: Vec<Fingers>,
    /// The pages of the review of this file that were shown.
    seen: BTreeSet<(usize, Page)>,
    /// Where the review is, and how many pages it has.
    at: (usize, usize),
    approved: bool,
    /// What was pressed since this page of the review came.
    pressed: Vec<Press>,
    /// The title of the page that is shown.
    title: String,
    /// What Enter would take there, if the display says so.
    mark: Option<String>,
    /// What the title of the menu says about the wallet.
    wallet: String,
    dice_words: Vec<String>,
    expectations: usize,
    /// Every file that the program wanted to have on the card.
    saves: Vec<(String, Vec<u8>)>,
    /// Quarters of a second since the last key.
    quiet: u32,
}

impl Log {
    fn new_source(&mut self, file: &[u8], wallet: bool) {
        self.source = split(file);
        self.wallet_file = wallet.then(|| file.to_vec());
        self.seen.clear();
        self.approved = false;
    }

    fn page(&mut self, title: &str) {
        self.title = title.to_string();
        self.at = (0, 0);
        // Another page says "Wallet file too large".
        let wallet = title.strip_prefix("Wallet ");
        if let Some(wallet) = wallet.filter(|wallet| wallet.len() == 8) {
            self.wallet = wallet.to_string();
        }
        match title.strip_prefix("Shared wallet ") {
            Some(threshold) if threshold.contains(" of ") => self.opened(threshold),
            _ => {}
        }
        if ["Shared wallets", "Oxivault signer", "Locked"].contains(&title) {
            let closed = self.open.take().is_some();
            self.used &= title == "Shared wallets" && !closed;
        }
    }

    /// The menu of an open shared wallet is there. The user has approved this list, or wants to open the wallet of
    /// an approval that this wallet made.
    fn opened(&mut self, threshold: &str) {
        if self.open.is_none() {
            assert!(self.is_ours(), "opened for another wallet");
            assert!(self.approved, "nobody approved the list");
            let file = self.wallet_file.take().expect("opened without a file");
            let saved = List::saved(&file);
            let saved = saved.map(|(list, name)| (list.saved_page(&name), list));
            // The list is a line of the file, or behind the code of an approval.
            let code = file.get(7).map_or(0, |name| 72 + usize::from(*name));
            let all = file.split(|byte| *byte == b'\n').chain(file.get(code..));
            let lists = all.filter_map(|text| List::read(text.trim_ascii()));
            let lists = lists.map(|list| (list.pages(), list));
            let known = saved
                .into_iter()
                .chain(lists)
                .find(|(pages, _)| *pages == self.seen);
            let (_, list) = known.expect("not all of the list was shown, or it was changed");
            self.open = Some(list);
        }
        let (required, count) = self.open.as_ref().unwrap().threshold;
        assert_eq!(threshold, format!("{required} of {count}"));
    }

    /// What a page without a choice says.
    fn told(&self, title: &str, text: &str) {
        assert!(!text.contains("1019"), "the content of a code: {text}");
        let right = title == "The backup is right";
        if right || title == "Not the same wallet" {
            let words: Vec<_> = text.split_whitespace().collect();
            let (open, backup) = (words[2].trim_matches(','), words[4].trim_matches('.'));
            assert_eq!(open, self.wallet, "the open wallet has another fingerprint");
            assert_eq!(right, open == backup, "{title}: {text}");
        }
    }

    /// The word on the button for what the user has read.
    fn question(&self) -> &'static str {
        let saved = |(_, (title, _)): &(usize, Page)| title == "Saved approval";
        match self.wallet_file {
            None => "Sign",
            Some(_) if self.seen.iter().any(saved) => "Open",
            Some(_) => "Approve",
        }
    }

    fn dice_page<'a>(&mut self, title: &str, rows: impl Iterator<Item = &'a str>) {
        self.page(title);
        self.dice_words = rows
            .filter(|row| !row.is_empty())
            .map(|row| row.split_ascii_whitespace().collect::<Vec<_>>().join(" "))
            .collect();
    }

    /// A page that was read from the dots of the display.
    fn look(&mut self, look: &Look, board: Board) {
        self.mark = look.mark.clone();
        if board == Board::Cube && look.title != self.title {
            self.first_mark(&look.title);
        }
        let mut rows = look.rows.clone();
        match look.at {
            Some(at) => {
                // On the Cube the last page has the choice below its text.
                if look.mark.is_some() {
                    rows.truncate(3);
                }
                self.review_page(look.title.clone(), rows, at);
            }
            // The second question belongs to the last page.
            None if self.at.0 != 0 && look.title.starts_with(self.question()) => {
                self.title = look.title.clone();
            }
            None if look.title.starts_with("Words ") => {
                self.dice_page(&look.title, rows.iter().map(String::as_str));
            }
            None => {
                self.told(&look.title, &rows.join(" "));
                self.page(&look.title);
            }
        }
        let squeeze = |rows: &[String]| rows.concat().replace(' ', "");
        if let Some(Ok(index)) = look.title.strip_prefix("Address ").map(str::parse) {
            // The Cube has a menu with this title as well.
            if look.mark.is_none() {
                self.address_page(index, &squeeze(&look.rows));
            }
        }
        if look.title == "Saved" {
            let (name, _) = self.saves.last().expect("nothing was saved");
            assert_eq!(squeeze(&look.rows), name.replace(' ', ""), "another name");
        }
    }

    /// What signs, forgets or throws away must not be marked when its page comes.
    fn first_mark(&self, title: &str) {
        const ACTS: [&str; 10] = [
            "Sign the message",
            "Sign the payment",
            "Sign now",
            "Approve the list",
            "Approve now",
            "Open the wallet",
            "Open now",
            "Forget them",
            "Discard it",
            "Leave them",
        ];
        let mark = self.mark.as_deref().unwrap_or_default();
        let leaves = title.ends_with('?') && matches!(mark, "Leave" | "Switch off");
        assert!(
            !leaves && !ACTS.contains(&mark),
            "{mark} is marked at first"
        );
    }

    /// The address and the path on the page are those of the wallet's key with this number.
    fn address_page(&self, index: u32, text: &str) {
        let (address, path) = text.split_once("m/").expect("an address and its path");
        let numbers: Vec<u32> = path
            .split(['/', 'h'])
            .filter_map(|number| number.parse().ok())
            .collect();
        let (purpose, account, last) = match (&numbers[..], &self.open) {
            (&[48, 1, account, 2, 0, last], Some(_)) => (48, account, last),
            (&[purpose @ (84 | 86), 1, account, 0, last], None) => (purpose, account, last),
            _ => panic!("another path: {path}"),
        };
        assert_eq!(last, index, "another number");
        if self.is_ours() {
            let path = core::KeyPath {
                taproot: purpose == 86,
                account,
                change: false,
                index,
            };
            let key = match &self.open {
                Some(list) => list.key(path),
                None => WALLET.key(path),
            };
            let right =
                bitcoin::Address::from_script(&key.script, bitcoin::Network::Testnet).unwrap();
            assert_eq!(address, right.to_string(), "another address");
            assert!(key.path == path, "another account");
        }
    }

    /// What the user presses, before the program knows of it.
    fn press(&mut self, press: Press, board: Board) {
        self.quiet = 0;
        self.pressed.push(press);
        match board {
            Board::Q if matches!(press, Press::Letter(b'y' | b'Y')) => self.approve(),
            Board::Mk4 if press == Press::Letter(b'3') => self.approve(),
            // It takes all three buttons in this order, and the last press is on this row of the second question.
            Board::Cube
                if press == Press::Enter
                    && self.mark == Some(format!("{} now", self.question())) =>
            {
                let mut pressed = self.pressed.iter();
                let mut all = [Press::Up, Press::Enter, Press::Down, Press::Enter].iter();
                if all.all(|wanted| pressed.any(|press| press == wanted)) {
                    self.approve();
                }
            }
            _ => {}
        }
    }

    fn review_page(&mut self, title: String, mut rows: Vec<String>, at: (usize, usize)) {
        if self.wallet_file.is_none() {
            let marked = self
                .source
                .as_ref()
                .and_then(|s| s.first())
                .is_some_and(|global| global.iter().any(|(key, _)| key.first() == Some(&9)));
            let message = matches!(
                title.as_str(),
                "Sign a message" | "Message address" | "Message text" | "Sign this message?"
            );
            assert_eq!(message, marked, "payment and message reviews crossed");
            if message {
                assert!(self.open.is_none());
                for row in &mut rows {
                    *row = row.replace('\x7f', "␣");
                }
            }
        }
        for row in &mut rows {
            row.truncate(row.trim_end().len());
        }
        rows.retain(|row| !row.is_empty());
        if self.at != at {
            self.pressed.clear();
        }
        self.title = title.clone();
        self.at = at;
        // On the Cube the choice can have a page of its own.
        if !rows.is_empty() {
            self.seen.insert((at.0, (title, rows)));
        }
        self.felt.clear();
    }

    /// The last touch was one finger that went down on *Sign* and was lifted there.
    fn touched_sign(&self) -> bool {
        let nothing = |fingers: &Fingers| *fingers == Fingers::None;
        let felt = self.felt.strip_suffix(&[Fingers::None; 2]).unwrap();
        let from = felt.windows(2).rposition(|two| two.iter().all(nothing));
        let touch: Vec<_> = felt[from.expect("it was down before the page came") + 2..]
            .iter()
            .filter(|fingers| !nothing(fingers))
            .collect();
        let on_sign = |fingers: &Fingers| matches!(fingers, Fingers::One(8..=308, 500..=600));
        touch.iter().all(|fingers| **fingers != Fingers::More)
            && on_sign(touch[0])
            && on_sign(touch[touch.len() - 1])
    }

    fn approve(&mut self) {
        self.approved |= self.at.0 != 0 && self.at.0 == self.at.1;
    }

    /// Nobody was there for five minutes, and the program has had its chance to lock.
    fn time(&mut self) {
        assert!(
            self.quiet < LONGEST || self.title == "Locked",
            "not locked: {}",
            self.title
        );
        if self.title == "Locked" {
            self.quiet = 0;
        }
    }

    fn is_ours(&self) -> bool {
        self.wallet
            == WALLET
                .fingerprint
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>()
    }

    /// A signed file leaves the device.
    fn signed(&self, file: &[u8]) {
        assert!(
            self.is_ours(),
            "signed for keys that the wallet does not have"
        );
        let source = self.source.as_ref().expect("signed without a file");
        if source[0].iter().any(|(k, _)| k == &[9]) {
            use crate::payment::words;
            let tap = join(source) == message_vector(2);
            assert_eq!(join(source), message_vector(2 * usize::from(tap)));
            assert_eq!(file, message_vector(2 * usize::from(tap) + 1));
            assert!(self.approved && self.open.is_none());
            let address = if tap {
                words(&[
                    "tb1p ypyj 2hhz 2v8j",
                    "0vf0 cxvm xeaw h6sa",
                    "yrjf 28zp a9ya z4yq",
                    "c7ny 245q ymm5 gq",
                    "m/86h/1h/0h/1/4",
                ])
            } else {
                words(&[
                    "tb1q gasx frw8 u5cj",
                    "3gk7 dm4s fk06 c25x",
                    "c2k9 plgv jy",
                    "m/84h/1h/0h/1/4",
                ])
            };
            let review = [
                (
                    "Sign a message".into(),
                    words(&[
                        "No payment.",
                        "This proves control",
                        "of one address.",
                        "Box = space",
                        r"\n = line end",
                        r"\\ = one backslash",
                    ]),
                ),
                ("Message address".into(), address),
                ("Message text".into(), words(&["Hello␣Worl", "d"])),
                ("Sign this message?".into(), words(&["No payment."])),
            ];
            assert_eq!(self.seen, (1..).zip(review).collect());
            return;
        }
        let expected = judge(&join(source), self.open.as_deref());
        let expected = expected.expect("signed what must be refused");
        check_signed(file, &expected);
        let pages: BTreeSet<_> = (1..).zip(pages(&expected)).collect();
        assert_eq!(self.seen, pages, "not everything was shown");
        assert!(self.approved, "nobody approved");
    }

    /// An approval goes to the card.
    fn approval(&self, name: &str, file: &[u8]) {
        let open = self.open.as_ref().expect("no list was approved");
        let (list, inside) = List::saved(file).expect("a wrong code");
        assert!(list.same_as(open), "the approval of another list");
        let bad = |letter| "\"*/:<>?\\|".contains(letter);
        assert!(name.starts_with(&format!("wallet-{}", inside.replace(bad, "_"))));
    }

    /// The text for a wallet that watches the account.
    fn account(&self, text: &[u8]) {
        let text = std::str::from_utf8(text).unwrap();
        // This signer's key for a shared wallet has no descriptor around it.
        if let Some(rest) = text.strip_prefix(&format!("[{}/48h/1h/", self.wallet)) {
            let (account, key) = rest.split_once("h/2h]").unwrap();
            let account: u32 = account.parse().unwrap();
            if self.is_ours() {
                assert_eq!(key, WALLET.account(48, account), "another shared key");
            }
            assert!(key.starts_with("tpub") && key.len() == 111);
            return;
        }
        let (start, purpose) = if text.starts_with("tr(") {
            ("tr", 86)
        } else {
            ("wpkh", 84)
        };
        let origin = format!("{start}([{}/{purpose}h/1h/", self.wallet);
        let rest = text.strip_prefix(&origin).expect("another origin");
        let (account, rest) = rest.split_once("h]").unwrap();
        let key = rest.split('/').next().unwrap();
        let account: u32 = account.parse().unwrap();
        if self.is_ours() {
            assert_eq!(key, WALLET.account(purpose, account), "another key");
        }
        let tail = rest[key.len()..]
            .strip_prefix("/<0;1>/*)#")
            .expect("more in the text");
        assert!(key.starts_with("tpub") && tail.len() == 8);
    }
}

// ---- The device ----

struct World<'a> {
    script: Script<'a>,
    disk: Disk,
    food: &'a Food,
    log: Log,
    scanning: bool,
    /// What is scanned is the list of a shared wallet.
    for_wallet: bool,
    /// What is scanned is a code of seed words.
    for_words: bool,
    parts: Parts,
    text: Vec<u8>,
    /// What the Q shows, and whether that was read.
    frame: Vec<u8>,
    read: bool,
    fingers: VecDeque<Fingers>,
    /// After so many looks at the card somebody puts this one in.
    other_card: Option<(usize, Disk)>,
}

impl World<'_> {
    fn open(&mut self) -> Result<Volume, FileError> {
        match self.other_card.take() {
            Some((0, other)) => self.disk = other,
            Some((left, other)) => self.other_card = Some((left - 1, other)),
            None => {}
        }
        let food = self.food;
        Volume::open(&mut Fed(&mut self.disk, food)).map_err(file_error)
    }

    /// The next step, with those that need a look at the page turned into others.
    fn step(&mut self) -> Result<Step, Off> {
        self.food.0.set(PORTIONS);
        self.log.time();
        // It may be a code of seed words.
        assert!(
            self.scanning || self.text.iter().all(|byte| *byte == 0),
            "the scanned text stays"
        );
        loop {
            let Some(step) = self.script.next.pop_front() else {
                let steps = self.script.choose().ok_or(Off)?;
                self.script.next.extend(steps);
                continue;
            };
            match step {
                Step::Expect(title, rows) => {
                    assert_eq!(self.log.title, title, "unexpected page in dice setup");
                    if !rows.is_empty() {
                        assert_eq!(
                            self.log.dice_words, rows,
                            "different words on the backup page"
                        );
                    }
                    self.log.expectations += 1;
                }
                Step::ReadAll(most) => {
                    let (number, count) = self.log.at;
                    if number < count && most > 0 {
                        self.script.next.push_front(Step::ReadAll(most - 1));
                        let next = if self.script.touch {
                            beside(2, 3, LAST, HIGH)
                        } else {
                            Step::Key(Press::Right)
                        };
                        return Ok(next);
                    }
                }
                Step::Take {
                    label,
                    first,
                    before,
                } => {
                    let mark = self.log.mark.clone();
                    let letter = |text: &str| match text.as_bytes() {
                        [letter] if letter.is_ascii_alphabetic() => {
                            Some(letter.to_ascii_lowercase())
                        }
                        _ => None,
                    };
                    let wanted = letter(&label).filter(|_| self.script.board == Board::Cube);
                    // Where the first mark is neither on a letter nor on this row above them, there are none.
                    let above = mark.as_deref() == Some("These are all words");
                    let lost = wanted.is_some()
                        && first.is_none()
                        && !above
                        && mark.as_deref().and_then(letter).is_none();
                    // The shorter way round to those in the second half of the alphabet.
                    let next = if wanted > Some(b'm') {
                        Press::Up
                    } else {
                        Press::Down
                    };
                    if mark.as_ref() == Some(&label) {
                        return Ok(Step::Key(Press::Enter));
                    }
                    if !lost && mark.is_some() && mark != before && mark != first {
                        self.script.next.push_front(Step::Take {
                            label,
                            first: first.or(mark.clone()),
                            before: mark,
                        });
                        return Ok(Step::Key(next));
                    }
                }
                Step::Ticks(0) => {}
                Step::Ticks(count) => {
                    // Drawing codes takes long.
                    let codes = self.log.title == QR_CODE;
                    let left = if codes { (count - 1).min(8) } else { count - 1 };
                    self.script.next.push_front(Step::Ticks(left));
                    return Ok(Step::Ticks(1));
                }
                Step::Scan(_) | Step::Unreadable if !self.scanning => {}
                step => return Ok(step),
            }
        }
    }

    fn scan_one(&mut self, code: Vec<u8>) {
        if self.for_wallet {
            self.log.new_source(&code, true);
        } else if !self.for_words {
            let _ = self.parts.add(&code);
        }
        self.text = code;
    }
}

/// Each block of a card feeds the watchdog.
struct Fed<'a>(&'a mut Disk, &'a Food);

impl Blocks for Fed<'_> {
    fn block(
        &mut self,
        number: u32,
        bytes: &mut oxivault_signer_files::Block,
    ) -> Result<(), oxivault_signer_files::CardError> {
        self.1.earned(1);
        self.0.block(number, bytes)
    }
}

impl oxivault_signer_files::Store for Fed<'_> {
    fn write(
        &mut self,
        number: u32,
        bytes: &oxivault_signer_files::Block,
    ) -> Result<(), oxivault_signer_files::CardError> {
        self.1.earned(1);
        oxivault_signer_files::Store::write(self.0, number, bytes)
    }
}

impl Device for World<'_> {
    fn scan(&mut self) -> bool {
        if self.script.board == Board::Mk4 {
            return false;
        }
        self.scanning = self.script.input.below(16) != 1;
        self.for_wallet = self.log.title == "Shared wallets";
        let menus = ["Oxivault signer", "Check a backup", "Is the drawing right?"];
        self.for_words = menus.contains(&&self.log.title[..]);
        self.parts = Parts::default();
        self.scanning
    }

    fn stop_scanning(&mut self) {
        self.scanning = false;
        if let Some(file) = self.parts.file() {
            let file = match self.parts.is_packed() {
                true => decompress_to_vec_with_limit(&file, LARGEST).unwrap_or_default(),
                false => file,
            };
            self.log.new_source(&file, false);
            self.log.used = true;
        }
    }

    fn scanned(&self) -> &[u8] {
        &self.text
    }

    fn forget_scan(&mut self) {
        self.text.fill(0);
    }

    fn list(&mut self, files: &mut Files) -> Result<(), FileError> {
        let volume = self.open()?;
        list(&mut Fed(&mut self.disk, self.food), &volume, files)
    }

    fn read(&mut self, file: &File, memory: &mut [u8]) -> Result<usize, FileError> {
        // A wallet that was closed has left nothing. The memory for a list has no other use.
        let wallet = memory.len() == WALLET_FILE;
        assert!(
            !wallet && self.log.used || memory.iter().all(|byte| *byte == 0),
            "the file of a closed wallet stays"
        );
        self.log.used |= !wallet;
        let volume = self.open()?;
        let length = read(&mut Fed(&mut self.disk, self.food), &volume, file, memory)?;
        self.log.new_source(&memory[..length], wallet);
        Ok(length)
    }

    fn save(&mut self, name: &Name, bytes: &[u8]) -> Result<(), FileError> {
        let text = String::from_utf8(name.as_bytes().to_vec()).unwrap();
        if text.ends_with(".txt") {
            self.log.account(bytes);
        } else if text.ends_with(".approval") {
            self.log.approval(&text, bytes);
        } else {
            assert!(text.contains("-signed"), "{text}");
            self.log.signed(bytes);
        }
        self.log.saves.push((text, bytes.to_vec()));
        let volume = self.open()?;
        save(&mut Fed(&mut self.disk, self.food), &volume, name, bytes)
    }
}

// The Q, the Mk4 and the Cube. What they show is read from the dots.

impl Panel for World<'_> {
    fn show(&mut self, frame: &Frame) {
        if self.frame != frame.bytes() {
            self.frame = frame.bytes().to_vec();
            self.read = false;
        }
    }

    fn show_screen(&mut self, frame: &mut Frame, screen: &Screen<'_>) {
        if self.script.board != Board::Mk4 {
            screen.draw(frame);
            return self.show(frame);
        }
        oled::draw(screen, |bank, columns| {
            for (x, column) in columns.iter().enumerate() {
                for y in 0..8 {
                    let color = [Color::Black, Color::White][usize::from(column >> y & 1)];
                    frame.set(x, bank * 8 + y, color);
                }
            }
        });
        self.show(frame);
    }

    fn menu_key(&self, key: Press) -> Press {
        match self.script.board {
            Board::Mk4 => oled::direction(key),
            _ => key,
        }
    }

    fn wait(&mut self) -> Result<Event, Off> {
        let board = self.script.board;
        if !self.read {
            self.read = true;
            let look = match board {
                Board::Mk4 => on_mk4(&self.frame),
                Board::Cube => on_cube(&self.frame),
                _ => on_q(&self.frame),
            };
            self.log.look(&look, board);
        }
        Ok(match self.step()? {
            Step::Key(press) => {
                let press = board.press(press);
                self.log.press(press, board);
                Event::Key(press)
            }
            Step::Scan(code) => {
                self.scan_one(code);
                Event::Scanned
            }
            Step::Unreadable => Event::Unreadable,
            _ => {
                self.log.quiet += 1;
                Event::Tick
            }
        })
    }
}

// The other board. Its pages are taken on their way to the glass.

impl Glass for World<'_> {
    fn fill(&mut self, area: Area, _: touch::Color) {
        assert!(
            area.x + area.width <= WIDTH && area.y + area.height <= HEIGHT,
            "beyond the edge"
        );
    }

    fn wait(&mut self) -> Result<touch::Event, Off> {
        let event = self.next()?;
        if let touch::Event::Fingers(fingers) = event {
            self.log.felt.push(fingers);
        }
        Ok(event)
    }
}

impl World<'_> {
    fn next(&mut self) -> Result<touch::Event, Off> {
        if let Some(fingers) = self.fingers.pop_front() {
            self.food.0.set(PORTIONS);
            return Ok(touch::Event::Fingers(fingers));
        }
        Ok(match self.step()? {
            Step::Tap(x, y) => {
                self.log.quiet = 0;
                self.fingers.extend([
                    Fingers::None,
                    Fingers::One(x, y),
                    Fingers::None,
                    Fingers::None,
                ]);
                touch::Event::Fingers(Fingers::None)
            }
            Step::Feel(fingers) => {
                self.log.quiet = 0;
                self.fingers.extend(fingers);
                touch::Event::Fingers(Fingers::None)
            }
            Step::Scan(code) => {
                self.scan_one(code);
                touch::Event::Scanned
            }
            Step::Unreadable => touch::Event::Unreadable,
            Step::Ticks(_) => {
                self.log.quiet += 1;
                touch::Event::Tick
            }
            _ => touch::Event::Fingers(Fingers::None),
        })
    }
}

/// A face that says what it was asked to show.
struct Spy<'a, 'b>(Touch<'a, World<'b>>);

impl Spy<'_, '_> {
    fn log(&mut self) -> &mut Log {
        &mut self.0.device().log
    }
    fn title(&mut self, title: &[u8]) {
        self.log().page(std::str::from_utf8(title).unwrap());
    }
}

impl<'b> Face for Spy<'_, 'b> {
    type Device = World<'b>;
    const UPDATES: bool = <Touch<'_, World<'b>> as Face>::UPDATES;
    const NO_CARD: &'static str = <Touch<'_, World<'b>> as Face>::NO_CARD;
    const LOCKED: &'static str = <Touch<'_, World<'b>> as Face>::LOCKED;

    fn device(&mut self) -> &mut World<'b> {
        self.0.device()
    }
    fn wipe(&mut self) {
        self.0.wipe();
    }
    fn was_quiet(&mut self) -> bool {
        self.0.was_quiet()
    }
    fn tell(&mut self, title: &[u8], warns: bool, text: &str) -> Result<(), Off> {
        self.title(title);
        self.log().told(std::str::from_utf8(title).unwrap(), text);
        self.0.tell(title, warns, text)
    }
    fn wait_for(&mut self, text: &str) {
        self.0.wait_for(text);
    }
    fn choose(&mut self, title: &[u8], rows: &[&[u8]]) -> Result<Choice, Off> {
        self.title(title);
        self.0.choose(title, rows)
    }
    fn choose_file(&mut self, files: &Files) -> Result<Option<File>, Off> {
        self.title(b"Which file?");
        self.0.choose_file(files)
    }
    fn enter_words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        self.title(b"Words");
        self.0.enter_words(words)
    }
    fn enter_passphrase(&mut self, passphrase: &mut Secret<Passphrase>) -> Result<bool, Off> {
        self.title(b"Passphrase");
        self.0.enter_passphrase(passphrase)
    }
    fn enter_approval_name(&mut self, name: &mut Secret<Passphrase>) -> Result<bool, Off> {
        self.title(b"Approval name");
        self.0.enter_approval_name(name)
    }
    fn enter_throws(&mut self, throws: &mut Secret<Throws>, minimum: usize) -> Result<bool, Off> {
        self.title(b"Throw the dice");
        self.0.enter_throws(throws, minimum)
    }
    fn words_page(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; core::ROWS],
        back: bool,
        then: Then,
    ) -> Result<Key, Off> {
        let text = |bytes| std::str::from_utf8(bytes).unwrap();
        self.log()
            .dice_page(text(title), rows.iter().map(|row| text(row)));
        self.0.words_page(title, rows, back, then)
    }
    fn code_part(&mut self, part: &CodePart<'_>) -> Result<Key, Off> {
        self.title(part.title().as_bytes());
        self.0.code_part(part)
    }
    fn enter_number(&mut self, field: NumberFor) -> Result<Option<u32>, Off> {
        self.title(field.title());
        self.0.enter_number(field)
    }
    fn receiving(&mut self, page: &AddressPage) -> Result<AddressKey, Off> {
        self.title(page.title().as_bytes());
        let rows = page.rows().map(|row| row.as_bytes().to_vec()).concat();
        let text = String::from_utf8(rows).unwrap().replace(' ', "");
        self.log().address_page(page.path.index, &text);
        self.0.receiving(page)
    }
    fn receiving_code(
        &mut self,
        painter: &mut Painter,
        page: &AddressPage,
    ) -> Result<Result<(), Refusal>, Off> {
        self.title(QR_CODE.as_bytes());
        self.0.receiving_code(painter, page)
    }
    fn listen(&mut self, progress: &Progress) -> Result<Heard, Off> {
        self.title(b"Scan");
        self.0.listen(progress)
    }
    fn review_rows(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; core::ROWS],
        number: usize,
        count: usize,
        action: ReviewAction,
    ) -> Result<Key, Off> {
        let text = |text: &[u8]| String::from_utf8(text.to_vec()).unwrap();
        self.log()
            .review_page(text(title), rows.map(text).to_vec(), (number, count));
        let key = self.0.review_rows(title, rows, number, count, action)?;
        if matches!(key, Key::Approve) {
            let button = match action {
                ReviewAction::Sign => "Sign",
                ReviewAction::ApproveList => "Approve",
                ReviewAction::OpenWallet => "Open",
            };
            assert_eq!(self.log().question(), button);
            assert!(self.log().touched_sign(), "nobody touched {button}");
            self.log().approve();
        }
        Ok(key)
    }
    fn show_series(
        &mut self,
        painter: &mut Painter,
        codes: &Splitter<'_>,
        size: Size,
    ) -> Result<Result<(), Refusal>, Off> {
        self.title(QR_CODE.as_bytes());
        let mut parts = Parts::default();
        let mut text = [0; 4296];
        for i in 0..codes.total() {
            let length = codes
                .part(i, &mut text)
                .ok()
                .expect("a part that cannot be made");
            assert!(parts.add(&text[..length]).is_ok());
        }
        let file = parts.file().expect("not all of the file");
        self.log().signed(&file);
        self.0.show_series(painter, codes, size)
    }
    fn show_text(
        &mut self,
        painter: &mut Painter,
        text: &[u8],
    ) -> Result<Result<(), Refusal>, Off> {
        self.title(QR_CODE.as_bytes());
        self.log().account(text);
        self.0.show_text(painter, text)
    }
    fn saved(&mut self, name: &Name) -> Result<(), Off> {
        self.title(b"Saved");
        self.0.saved(name)
    }
}

// ---- One life of a device ----

struct Room {
    file: Box<[u8; LARGEST]>,
    wallet_file: Box<[u8; WALLET_FILE]>,
    joiner: Box<Joiner>,
    painter: Box<Painter>,
    unpacker: Box<Unpacker>,
    files: Box<Files>,
    keys: Vec<WalletKey>,
    signatures: Vec<Signature>,
}

thread_local! {
    static ROOM: RefCell<Room> = RefCell::new(Room {
        file: Box::new([0; LARGEST]),
        wallet_file: Box::new([0; WALLET_FILE]),
        joiner: Box::new(Joiner::new()),
        painter: Box::new(new_painter()),
        unpacker: Box::new(Unpacker::new()),
        files: Box::new(Files::new()),
        keys: vec![WalletKey::EMPTY; core::MAX_INPUTS + core::MAX_OUTPUTS],
        signatures: vec![Signature::EMPTY; core::MAX_INPUTS],
    });
}

fn new_painter() -> Painter {
    let mut painter = Painter::new();
    painter.hurry();
    painter
}

pub fn run(bytes: &[u8]) {
    ROOM.with_borrow_mut(|room| {
        if let Some(dice) = bytes.strip_prefix(b"dice") {
            dice_setup(Input::new(dice), room);
        } else {
            let rest = bytes.strip_prefix(b"MSG");
            live(Input::new(rest.unwrap_or(bytes)), room, rest.is_some());
        }
    });
}

/// The codes of a file, as an honest computer sends them.
fn series(file: &[u8], packed: bool) -> Vec<Vec<u8>> {
    let packed = packed.then(|| compress_to_vec(file, 6));
    let Ok(splitter) = Splitter::new(packed.as_deref().unwrap_or(file), 619) else {
        panic!("an empty file")
    };
    let part = |i| {
        let mut text = vec![0; 619];
        let Ok(length) = splitter.part(i, &mut text) else {
            panic!("no such part")
        };
        text.truncate(length);
        if packed.is_some() {
            text[2] = b'Z';
        }
        text
    };
    (0..splitter.total()).map(part).collect()
}

/// A list, a saved approval of it and another list, each as it should be or not. Payments are from the first one, if
/// it can be opened.
fn wallet_files(input: &mut Input) -> (Rc<List>, Vec<Vec<u8>>) {
    let first = a_list(input).0;
    let usual = || List::read(&a_list(&mut Input::new(&[])).0).unwrap();
    let list = List::read(&first).unwrap_or_else(usual);
    let other = a_list(input).0;
    let mut saved = list.approval(b"Savings");
    let code = MAGIC.len() + 1 + 7 + 64;
    match input.below(8) {
        1 => saved[input.below(code)] ^= 1 << input.below(8),
        2 => {
            let at = input.half() as usize % saved.len();
            saved[at] ^= 1 << input.below(8);
        }
        3 => drop(saved.splice(code.., other.clone())),
        4 => saved[MAGIC.len() + 1] ^= 1,
        5 => saved.truncate(input.half() as usize % saved.len()),
        _ => {}
    }
    let one_branch = |n: &str| list.text().replace("<0;1>", n).into_bytes();
    let first = match input.below(8) {
        // As Sparrow writes it.
        3 => {
            let (receive, change) = (one_branch("0"), one_branch("1"));
            [
                b"# Both\n",
                &first[..],
                b"\n\n# Receive\r\n",
                &receive,
                b"\n# Change\n",
                &change,
            ]
            .concat()
        }
        4 => [b"\r\n ", &first[..], b" \r\n"].concat(),
        5 => [&first[..], b"\n", &other].concat(),
        6 => [&first[..], &[b'\n'; WALLET_FILE]].concat(),
        _ => first,
    };
    (list, vec![first, saved, other])
}

fn message_vector(line: usize) -> Vec<u8> {
    let hex = include_str!("../../compare/data/message.txt")
        .lines()
        .nth(line)
        .unwrap();
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn live(mut input: Input, room: &mut Room, messages: bool) {
    let first = input.byte();
    let board = Board::of(first);
    let mut disk = Disk::new(&FORMATTED[input.below(FORMATTED.len())]);
    let shared = (first >= SHARED).then(|| wallet_files(&mut input));
    let (list, wallets) = shared.map_or((None, vec![]), |(list, files)| (Some(list), files));
    let wallet_names = ["1 list.txt", "2 saved.approval", "3 other.wallet"];
    let mut files: Vec<_> = wallet_names
        .into_iter()
        .zip(wallets.iter().cloned())
        .collect();
    let mut all = vec![];
    for (name, data) in [
        ("a payment.psbt", 0),
        ("Second.PSBT", Board::data_pages(first)),
    ] {
        if messages {
            let mut file = message_vector(2 * usize::from(input.flag()));
            match input.below(4) {
                1 => {
                    let i = input.below(file.len());
                    file[i] ^= input.byte();
                }
                2 => file.truncate(input.below(file.len())),
                3 => {
                    // A payment with a message field is neither request.
                    if let Some(mut maps) = split(&build_long(&mut input, 0, list.as_deref()).0)
                        .filter(|v| !v.is_empty())
                    {
                        maps[0].push((vec![9], b"Proof".to_vec()));
                        file = join(&maps);
                    }
                }
                _ => {}
            }
            if !file.is_empty() {
                all.push(series(&file, input.flag()));
                files.push((name, file));
            }
            continue;
        }
        let (file, _) = match &list {
            // A payment of its own piece, so that the script stays where it is. The less there is, the simpler it gets.
            Some(_) => {
                let length = input.below(64);
                let piece = &mut Input::new(input.bytes(length));
                build_long(piece, data, list.as_deref())
            }
            None => build_long(&mut input, data, None),
        };
        if !file.is_empty() {
            all.push(series(&file, input.flag()));
            files.push((name, file));
        }
    }
    if all.is_empty() {
        return;
    }
    for (name, file) in files {
        let library = disk.library();
        let made = library
            .root_dir()
            .create_file(name)
            .and_then(|mut new| new.write_all(&file));
        drop(made);
        drop(library);
    }
    let trouble = input.below(8);
    // More files than the list has, or none.
    let (more, none) = (trouble == 4, trouble == 5);
    if more || none {
        let there = names(&disk);
        let library = disk.library();
        let root = library.root_dir();
        for i in 0..if more { 70 } else { 0 } {
            let _ = root.create_file(&format!("{i}.psbt"));
        }
        for name in there.values().filter(|_| none) {
            let _ = root.remove(name);
        }
    }
    // Somewhere on the way the card fails, becomes another one, or the power goes while it is written.
    let mut before = disk.calm();
    let mut other_card = None;
    match trouble {
        1 => {
            // For a while, or from then on.
            let at = input.half() as usize % 1000;
            disk.fails = at..at + [1, 20, 1 << 30][input.below(3)];
            let errors = [Broken, Missing, Strange, Locked];
            disk.error = errors[input.below(4)];
        }
        2 => {
            let other = Disk::new(&FORMATTED[input.below(FORMATTED.len())]);
            // A new card does not answer before it is woken, so this happens between two looks at the card.
            other_card = Some((input.below(6), other));
        }
        3 => disk.torn = Some((input.below(64), input.half() as usize % 513, input.flag())),
        _ => {}
    }
    let locked_out = input.below(8) == 0;
    let mut script = Script {
        input,
        next: VecDeque::new(),
        left: 60,
        board,
        touch: board == Board::Specter,
        series: all,
        wallets,
    };
    if !locked_out {
        script.next = script.unlock().into();
        if list.is_some() {
            script.next.extend(script.home(7));
            let open = script.open();
            script.next.extend(open);
        }
    }
    let food = Food(Cell::new(PORTIONS));
    let mut world = World {
        script,
        disk,
        food: &food,
        log: Log::default(),
        scanning: false,
        for_wallet: false,
        for_words: false,
        parts: Parts::default(),
        text: vec![],
        frame: vec![],
        read: true,
        fingers: VecDeque::new(),
        other_card,
    };
    run_device(&mut world, room);
    let World {
        disk,
        log,
        other_card,
        ..
    } = world;
    if trouble == 2 && other_card.is_none() {
        before = Disk::new(disk.base);
    }
    card_after(&before, &disk.calm(), &log, trouble != 0);
    nothing_stays(room);
}

/// The memory that the program has borrowed says nothing about the wallet and its payments. Of the names of the
/// files and of the state of the unpacker, nothing outside of the program can tell.
fn run_device(world: &mut World<'_>, room: &mut Room) {
    let memory = Memory {
        file: &mut room.file,
        wallet_file: &mut room.wallet_file,
        joiner: &mut room.joiner,
        painter: &mut room.painter,
        unpacker: &mut room.unpacker,
        files: &mut room.files,
        keys: &mut room.keys,
        signatures: &mut room.signatures,
        stack: 1,
    };
    let curve = Working(world.food);
    let mut frame = Frame::new();
    match world.script.board {
        Board::Specter => program(&curve, &mut Spy(Touch::new(world)), memory),
        Board::Q => run_with_keys(&curve, world, &mut frame, memory),
        Board::Mk4 => run_mk4(&curve, world, &mut frame, memory),
        Board::Cube => program(&curve, &mut Cube::new(world, &mut frame), memory),
    };
    let empty = |picture: &[u8]| picture == Frame::new().bytes();
    assert!(empty(frame.bytes()), "a picture stays");
    // Their displays keep it without the program.
    let keeps = matches!(world.script.board, Board::Mk4 | Board::Cube);
    assert!(
        !keeps || empty(&world.frame),
        "a picture stays on the display"
    );
    assert!(
        world.text.iter().all(|byte| *byte == 0),
        "the scanned text stays"
    );
}

fn dice_setup(mut input: Input<'_>, room: &mut Room) {
    let board = Board::of(input.byte());
    let touch = board == Board::Specter;
    let long = input.flag();
    let wrong = input.flag();
    let mut script = Script {
        input: Input::new(&[]),
        next: VecDeque::new(),
        left: 0,
        board,
        touch,
        series: vec![],
        wallets: vec![],
    };
    let rolls = include_str!("../../compare/data/dice.txt")
        .trim_end()
        .as_bytes();
    let rolls = &rolls[..if long { 99 } else { 50 }];
    let hash = sha256::Hash::hash(rolls).to_byte_array();
    let mut entropy = hash[..if long { 32 } else { 16 }].to_vec();
    let written = bip39::Mnemonic::from_entropy(&entropy).unwrap().to_string();
    if wrong {
        // Both sentences have valid checksums and share their first word.
        let at = 2 + input.below(entropy.len() - 2);
        entropy[at] ^= 1;
    }
    let typed = bip39::Mnemonic::from_entropy(&entropy).unwrap();
    let action = |button, press| {
        if touch {
            beside(button, 3, LAST, HIGH)
        } else {
            Step::Key(press)
        }
    };
    let expect = |title: &str| Step::Expect(title.into(), vec![]);
    let dice = script.row(script.entry(2, 1, 9));
    let mut steps = [script.go_on(), dice, script.row(long as usize)].concat();
    steps.push(expect("Throw the dice"));
    for digit in rolls {
        if board == Board::Cube {
            steps.push(take(&char::from(*digit).to_string()));
            continue;
        }
        let i = (digit - b'1') as usize;
        steps.push(if touch {
            beside(i % 3, 3, 396 + i / 3 * (HIGH + GAP), HIGH)
        } else {
            Step::Key(Press::Letter(*digit))
        });
    }
    steps.push(match board {
        Board::Cube => take("Make"),
        _ => action(2, Press::Enter),
    });
    steps.push(expect("Keep these private"));
    steps.push(action(2, Press::Enter));
    let words: Vec<_> = written.split(' ').collect();
    for (page, chunk) in words.chunks(6).enumerate() {
        let first = page * 6 + 1;
        let end = first + 5;
        let rows = chunk
            .iter()
            .enumerate()
            .map(|(i, word)| format!("{} {word}", first + i))
            .collect();
        steps.push(Step::Expect(format!("Words {first} to {end}"), rows));
        steps.push(action(
            2,
            if end == words.len() {
                Press::Enter
            } else {
                Press::Down
            },
        ));
    }
    steps.extend(script.enter_sentence(typed.words()));
    if wrong {
        let wrong_number = words
            .iter()
            .copied()
            .zip(typed.words())
            .position(|(a, b)| a != b)
            .unwrap()
            + 1;
        assert!(wrong_number > 1);
        steps.push(expect(&format!("Word {wrong_number} is wrong")));
    } else {
        // The code of the words, all parts of it, and the drawing before the scanner.
        steps.push(expect("Draw them as a code?"));
        steps.extend(script.row(0));
        steps.push(expect("Keep this private"));
        steps.extend(script.go_on());
        let across: usize = if long { 6 } else { 5 };
        for i in 0..across * across {
            let (row, column) = (char::from(b'A' + (i / across) as u8), i % across + 1);
            let (number, all) = (i + 1, across * across);
            steps.push(expect(&format!(
                "Hide this: {row}{column}, {number} of {all}"
            )));
            let last = number == all;
            steps.push(script.turn(if last { Press::Enter } else { Press::Down }));
        }
        if board == Board::Mk4 {
            steps.push(expect("Not checked yet"));
            steps.extend(script.go_on());
            steps.push(expect("Is the drawing right?"));
            steps.extend(script.row(1));
        } else {
            let number = |word| bip39::Language::English.find_word(word).unwrap();
            let digits = typed.words().map(|word| format!("{:04}", number(word)));
            steps.push(expect("Is the drawing right?"));
            steps.extend(script.row(0));
            steps.push(Step::Scan(digits.collect::<String>().into_bytes()));
            steps.push(expect("The drawing is right"));
            steps.extend(script.go_on());
        }
        steps.push(expect(match board {
            Board::Cube => "Passphrase: 0",
            _ => "Passphrase",
        }));
        steps.extend(script.enter_passphrase(""));
        let key = bitcoin::bip32::Xpriv::new_master(bitcoin::NetworkKind::Test, &typed.to_seed(""))
            .unwrap();
        let fingerprint = key.fingerprint(&bitcoin::secp256k1::Secp256k1::new());
        steps.push(expect(&format!("Wallet {fingerprint}")));
    }
    let expectations = steps
        .iter()
        .filter(|step| matches!(step, Step::Expect(..)))
        .count();
    script.next = steps.into();
    let food = Food(Cell::new(PORTIONS));
    let mut world = World {
        script,
        disk: Disk::new(&FORMATTED[0]),
        food: &food,
        log: Log::default(),
        scanning: false,
        for_wallet: false,
        for_words: false,
        parts: Parts::default(),
        text: vec![],
        frame: vec![],
        read: true,
        fingers: VecDeque::new(),
        other_card: None,
    };
    run_device(&mut world, room);
    assert_eq!(
        world.log.expectations, expectations,
        "dice setup ended early"
    );
    assert!(world.log.saves.is_empty(), "dice setup must use no files");
    assert_eq!(world.log.wallet.is_empty(), wrong);
    nothing_stays(room);
}

fn nothing_stays(room: &mut Room) {
    let zero = |bytes: &[u8]| bytes.iter().all(|byte| *byte == 0);
    assert!(zero(&room.file[..]), "the payment file stays");
    assert!(zero(&room.wallet_file[..]), "the signer list stays");
    assert!(
        zero(room.joiner.lend()),
        "the codes or the signed file stay"
    );
    let empty = |key: &WalletKey| {
        key.path == WalletKey::EMPTY.path && zero(&key.public_key) && zero(&key.tap_script)
    };
    assert!(room.keys.iter().all(empty), "public keys stay");
    assert!(zero(bytes(&room.signatures)), "signatures stay");
    assert!(
        bytes(std::slice::from_ref(&*room.painter)) == bytes(&[new_painter()]),
        "the last code stays"
    );
}

/// How these two kinds of values lie in the memory. Their fields have no gaps between them.
trait Whole {}
impl Whole for Signature {}
impl Whole for Painter {}

fn bytes<T: Whole>(values: &[T]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(values.as_ptr().cast(), size_of_val(values)) }
}

/// Every file that was there is as it was, and the new ones are those that the program has made.
fn card_after(before: &Disk, after: &Disk, log: &Log, trouble: bool) {
    let old = everything(before).unwrap();
    let new = everything(after).expect("the folder can no longer be read");
    let names = names(after);
    let mut made = 0;
    for entry in &new {
        if let Some(old) = old.iter().find(|old| old.place == entry.place) {
            assert!(old == entry, "another file has changed");
            continue;
        }
        made += 1;
        let name = &names[&entry.place];
        let wanted = |(save, bytes): &(String, Vec<u8>)| {
            save == name && entry.content.as_deref() == Some(bytes)
        };
        assert!(log.saves.iter().any(wanted), "nobody wanted {name}");
    }
    assert!(new.len() == old.len() + made, "a file is gone");
    assert!(trouble || made <= log.saves.len());
}
