//! The way of an image from a file to the boot program, which installs it.
//!
//! The updater has no input or output of its own. Whoever has the hardware gives it the file, stores
//! the words that it hands out, reads them back, shows the user what it says, and asks the boot program
//! about the PIN. A request to install comes out only at the end of this way, in this order:
//!
//! 1. [`open`](Updater::open) a file, [`take`](Updater::take) its pieces, [`close`](Updater::close) it.
//! 2. [`read_back`](Updater::read_back) all that was stored, and [`check`](Updater::check) it.
//! 3. The user reads what the image is and [`agree`](Updater::agree)s.
//! 4. The PIN. With fewer than [`FEW`] attempts left, the user agrees to each one before it.
//! 5. The user [`confirm`](Updater::confirm)s.

// A device has one updater, and it starts it by name.
// The translator does not know `contains`.
#![allow(clippy::new_without_default, clippy::manual_range_contains)]

use crate::image::{Image, Model, Reading, Verifier, LONGEST, SHORTEST};
use crate::problem::Problem;
use crate::unwrapping::{Unwrapper, HEAD, TAIL};

/// Where the image is put, counted from the start of the outer memory. The boot program wants this
/// number and not an address.
pub const START: u32 = 0x40_0000;
/// The outer memory, without the 2 KB at its end that belong to the boot program.
pub const MEMORY: u32 = 0x80_0000 - 0x800;
/// The longest piece of a file, and how many words can come from it.
pub const PIECE: usize = 512;
pub const PIECE_WORDS: usize = 128;
/// From here on, each attempt at the PIN needs its own consent.
pub const FEW: u32 = 8;

const _: () = assert!(START + LONGEST <= MEMORY);

/// Words for the outer memory: this many, from this place on.
#[derive(Clone, Copy)]
pub struct Stores {
    pub start: u32,
    pub count: usize,
}

/// A PIN for the boot program.
#[derive(Clone, Copy)]
pub struct Login {
    pub pin: [u8; 32],
    pub length: usize,
}

/// What the boot program is to install.
#[derive(Clone, Copy)]
pub struct Install {
    /// Counted from the start of the outer memory.
    pub start: u32,
    pub length: u32,
}

/// What comes next.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub enum Step {
    /// There is no image.
    Idle,
    /// Pieces of the file.
    File,
    /// The memory, read back.
    Memory,
    /// The user reads what the image is.
    Image,
    /// The user reads how few attempts are left.
    Few,
    /// The user types the PIN.
    Pin,
    /// The boot program says whether the PIN was right.
    Login,
    /// The user reads the last question.
    Confirm,
}

pub struct Updater {
    step: Step,
    file: Unwrapper,
    /// The bytes of the image that wait until their word is full.
    word: [u8; 4],
    /// The image as it came from the file, and as it came back from the memory.
    sent: Reading,
    back: Reading,
    /// How many attempts are left before the device destroys itself.
    left: u32,
}

impl Updater {
    pub fn new() -> Self {
        Updater {
            step: Step::Idle,
            file: Unwrapper::new((HEAD + TAIL) as u32),
            word: [0; 4],
            sent: Reading::new(),
            back: Reading::new(),
            left: 0,
        }
    }

    pub fn step(&self) -> Step {
        self.step
    }

    /// How many attempts at the PIN are left.
    pub fn left(&self) -> u32 {
        self.left
    }

    /// Forgets everything.
    pub fn cancel(&mut self) {
        *self = Updater::new();
    }

    /// Starts with a file of this size.
    pub fn open(&mut self, size: u32) -> Result<(), Problem> {
        self.cancel();
        let around = (HEAD + TAIL) as u32;
        if size < around + SHORTEST || size > around + LONGEST {
            return Err(Problem::Size);
        }
        self.file = Unwrapper::new(size);
        self.step = Step::File;
        Ok(())
    }

    /// Takes the next piece of the file, and puts the words that are to be stored into `words`.
    pub fn take(
        &mut self,
        piece: &[u8],
        words: &mut [u32; PIECE_WORDS],
    ) -> Result<Stores, Problem> {
        if self.step != Step::File || piece.len() > PIECE {
            return Err(Problem::OutOfTurn);
        }
        if piece.len() as u32 > self.file.missing() {
            self.cancel();
            return Err(Problem::Incomplete);
        }
        let start = START + (self.sent.length - self.sent.length % 4);
        let mut count = 0;
        for &byte in piece {
            count = self.take_byte(byte, words, count);
        }
        Ok(Stores { start, count })
    }

    fn take_byte(&mut self, byte: u8, words: &mut [u32; PIECE_WORDS], count: usize) -> usize {
        match self.file.add(byte) {
            None => count,
            Some(byte) => {
                let place = (self.sent.length % 4) as usize;
                self.word[place] = byte;
                self.sent.add(byte);
                if place == 3 {
                    words[count] = u32::from_le_bytes(self.word);
                    count + 1
                } else {
                    count
                }
            }
        }
    }

    /// The file has ended.
    pub fn close(&mut self) -> Result<(), Problem> {
        if self.step != Step::File {
            return Err(Problem::OutOfTurn);
        }
        if let Err(problem) = self.file.finish() {
            self.cancel();
            return Err(problem);
        }
        self.step = Step::Memory;
        Ok(())
    }

    /// How many bytes have been stored.
    pub fn stored(&self) -> u32 {
        self.sent.length
    }

    /// Takes the next bytes that the memory holds, from [`START`] on.
    pub fn read_back(&mut self, piece: &[u8]) -> Result<(), Problem> {
        if self.step != Step::Memory || piece.len() > PIECE {
            return Err(Problem::OutOfTurn);
        }
        if piece.len() as u32 > self.sent.length - self.back.length {
            self.cancel();
            return Err(Problem::Incomplete);
        }
        for &byte in piece {
            self.back.add(byte);
        }
        Ok(())
    }

    /// Checks the image for the device that will install it, and says what it is.
    pub fn check<V: Verifier>(&mut self, model: Model, verifier: &V) -> Result<Image, Problem> {
        if self.step != Step::Memory {
            return Err(Problem::OutOfTurn);
        }
        let checked = self.checked(model, verifier);
        match checked {
            Ok(_) => self.step = Step::Image,
            Err(_) => self.cancel(),
        }
        checked
    }

    fn checked<V: Verifier>(&self, model: Model, verifier: &V) -> Result<Image, Problem> {
        if !self.back.same_as(&self.sent) {
            return Err(Problem::Memory);
        }
        let image = self.back.image(model)?;
        if !self.back.signed_by(verifier, image.key) {
            return Err(Problem::Signature);
        }
        Ok(image)
    }

    /// The user has read what the image is, and wants it. `left` is how many attempts at the PIN the
    /// boot program has left.
    pub fn agree(&mut self, left: u32) -> Result<(), Problem> {
        if self.step != Step::Image {
            return Err(Problem::OutOfTurn);
        }
        self.ask(left);
        Ok(())
    }

    /// The next attempt at the PIN.
    fn ask(&mut self, left: u32) {
        self.left = left;
        self.step = if left < FEW { Step::Few } else { Step::Pin };
    }

    /// The user has read how few attempts are left, and wants to use one.
    pub fn use_one(&mut self) -> Result<(), Problem> {
        if self.step != Step::Few {
            return Err(Problem::OutOfTurn);
        }
        self.step = Step::Pin;
        Ok(())
    }

    /// The user has typed both parts of the PIN.
    pub fn typed(&mut self, first: &[u8], second: &[u8]) -> Result<Login, Problem> {
        if self.step != Step::Pin {
            return Err(Problem::OutOfTurn);
        }
        if !is_part(first) || !is_part(second) {
            return Err(Problem::NoPin);
        }
        let mut pin = [0; 32];
        pin[..first.len()].copy_from_slice(first);
        pin[first.len()] = b'-';
        pin[first.len() + 1..first.len() + 1 + second.len()].copy_from_slice(second);
        self.step = Step::Login;
        Ok(Login {
            pin,
            length: first.len() + 1 + second.len(),
        })
    }

    /// The boot program has tried the PIN. `left` is how many attempts it has left now.
    pub fn answered(&mut self, right: bool, left: u32) -> Result<(), Problem> {
        if self.step != Step::Login {
            return Err(Problem::OutOfTurn);
        }
        if right {
            self.left = left;
            self.step = Step::Confirm;
        } else {
            self.ask(left);
        }
        Ok(())
    }

    /// The user has read the last question, and wants the image installed.
    pub fn confirm(&mut self) -> Result<Install, Problem> {
        if self.step != Step::Confirm {
            return Err(Problem::OutOfTurn);
        }
        let length = self.back.length;
        self.cancel();
        Ok(Install {
            start: START,
            length,
        })
    }
}

/// Whether this is one of the two parts of a PIN.
fn is_part(digits: &[u8]) -> bool {
    if digits.len() < 2 || digits.len() > 6 {
        return false;
    }
    let mut all = true;
    for &digit in digits {
        all = all && digit >= b'0' && digit <= b'9';
    }
    all
}
