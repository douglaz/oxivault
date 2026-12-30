//! What the pages say. Text of an image or a card is shown only as letters.

use crate::card::Name;
use oxivault_signer_core::{Image, Model, Problem, COLUMNS, ROWS};
use oxivault_signer_files::{CardError, File, BLOCK};
use oxivault_signer_screen::{decimal, wrap, Line, Screen};

pub type Row = Line<COLUMNS>;

/// A page of rows that were put together.
pub struct Page {
    pub title: Line<26>,
    pub warns: bool,
    pub rows: [Row; ROWS],
    pub left: &'static [u8],
    pub right: &'static [u8],
}

impl Page {
    pub fn new(title: &[u8]) -> Self {
        Page {
            title: line(&[title]),
            warns: false,
            rows: [Row::new(); ROWS],
            left: b"Cancel: stop",
            right: b"Enter: go on",
        }
    }

    pub fn screen(&self) -> Screen<'_> {
        // One letter of room between them.
        debug_assert!(self.left.len() + self.right.len() <= 25);
        Screen {
            title: self.title.as_bytes(),
            warns: self.warns,
            rows: core::array::from_fn(|i| self.rows[i].as_bytes()),
            left: self.left,
            right: self.right,
            ..Screen::default()
        }
    }

    /// Rows of whole words.
    pub fn text(mut self, first: usize, text: &str) -> Self {
        let rows = wrap(text);
        let room = &mut self.rows[first..];
        assert!(rows[room.len()..].iter().all(|row| row.is_empty()));
        for (to, from) in room.iter_mut().zip(rows) {
            *to = line(&[from]);
        }
        self
    }

    pub fn warning(mut self) -> Self {
        self.warns = true;
        self
    }
}

/// As many letters as there is room for.
pub fn line<const N: usize>(parts: &[&[u8]]) -> Line<N> {
    let mut line = Line::new();
    for &letter in parts.iter().copied().flatten() {
        let shown = if matches!(letter, b' '..=b'~') {
            letter
        } else {
            b'?'
        };
        line.push(shown);
    }
    line
}

pub fn file(name: &Name, file: &File, i: usize, count: usize, model: Model) -> Page {
    let mut page = Page::new(b"Firmware on the card");
    for (row, part) in page.rows.iter_mut().zip(name.as_bytes().chunks(COLUMNS)) {
        *row = line(&[part]);
    }
    let kilobytes = decimal(file.size.div_ceil(1024));
    page.rows[3] = line(&[kilobytes.as_bytes(), b" KB"]);
    let (this, all) = (decimal(i as u32 + 1), decimal(count as u32));
    page.rows[4] = line(&[b"File ", this.as_bytes(), b" of ", all.as_bytes()]);
    if count > 1 {
        page.rows[5] = match model {
            Model::Q => line(&[b"Up, Down: another"]),
            Model::Mk4 => line(&[b"5/8 another file"]),
        };
    }
    page.left = b"Cancel: leave";
    page.right = b"Enter: check";
    page
}

pub fn progress(what: &[u8], done: u32, all: u32) -> Page {
    let mut page = Page::new(what);
    let percent = decimal((done as u64 * 100 / all.max(1) as u64) as u32);
    page.rows[2] = line(&[percent.as_bytes(), b" %"]);
    page.left = b"";
    page.right = b"";
    page
}

/// What an image is. `own` is the date of the running one.
pub fn image(image: &Image, own: &[u8; 8]) -> Page {
    let official = image.official();
    let mut page = Page::new(if official {
        b"Official firmware"
    } else {
        b"Developer firmware"
    });
    page.warns = !official;
    page.rows[0] = version(image);
    page.rows[1] = made(image);
    page.rows[2] = line(&[if image.date == *own {
        b"As old as this one".as_slice()
    } else if image.older_than(own) {
        b"Older than this one"
    } else {
        b"Newer than this one"
    }]);
    page.text_below(if official {
        "Signed by Coinkite."
    } else {
        "Anybody can sign like this. Who gave you this file?"
    })
}

impl Page {
    fn text_below(self, text: &str) -> Self {
        self.text(3, text)
    }
}

pub fn version(image: &Image) -> Row {
    let end = image.version.iter().position(|&b| b == 0);
    line(&[b"Version ", &image.version[..end.unwrap_or(8)]])
}

fn made(image: &Image) -> Row {
    let two = |byte: u8| [byte >> 4, byte & 15].map(|half| b"0123456789abcdef"[half as usize]);
    let [year, month, day, ..] = image.date.map(two);
    line(&[b"Made 20", &year, b"-", &month, b"-", &day])
}

pub fn few(left: u32) -> Page {
    let number = decimal(left);
    let mut page = Page::new(b"Few attempts left").warning();
    page = page.text(
        1,
        "After the last wrong PIN this device is destroyed, with everything in it.",
    );
    page.rows[0] = attempts(number.as_bytes(), left);
    page.left = b"Cancel: no";
    page.right = b"Enter: use one";
    page
}

pub fn attempts(number: &[u8], left: u32) -> Row {
    let more: &[u8] = if left == 1 {
        b" attempt left"
    } else {
        b" attempts left"
    };
    line(&[number, more])
}

/// `left` is how many attempts there are, if this is one.
pub fn pin(title: &[u8], typed: usize, left: Option<u32>) -> Page {
    let mut page = Page::new(title);
    page.rows[1] = line(&[&b"******"[..typed]]);
    if let Some(left) = left {
        page.rows[4] = attempts(decimal(left).as_bytes(), left);
    }
    page
}

pub fn last_question(image: &Image) -> Page {
    let mut page = Page::new(b"Install this now?").text(
        2,
        "Leave the card in. If the power fails, the device needs it.",
    );
    page.warns = true;
    page.rows[0] = version(image);
    page.left = b"Cancel: no";
    page.right = b"Enter: install";
    page
}

pub const FORBIDS_OLDER: &str =
    "After this firmware, no older one can ever be installed on this device again.";
pub const NO_FILE: &str =
    "There is no firmware on this card. Its name must end in .dfu and have at most 63 letters.";
pub const NO_PIN: &str =
    "This device installs nothing without a PIN. Set one now. Every firmware will ask for it.";
pub const OTHER_PIN: &str = "The second time it was another one.";
pub const INSTALLING: &str = "This takes a minute. The device starts again on its own.";

pub fn card(error: CardError, model: Model) -> &'static str {
    match error {
        CardError::Missing => match model {
            Model::Q => "Put a card with the firmware into the upper slot.",
            Model::Mk4 => "Put a card with the firmware into the slot.",
        },
        CardError::Strange => "The card does not answer. Take it out and put it in again.",
        CardError::Locked => "The card is locked with a password. Use another one.",
        CardError::Broken => "The card cannot be read. Try again, or use another one.",
        CardError::Format => "This card is not in FAT format. Format it with a computer.",
    }
}

pub fn problem(problem: Problem, model: Model) -> &'static str {
    match problem {
        Problem::Size => "This file has the wrong size for a firmware.",
        Problem::Incomplete => "The file ends too early. Copy it to the card again.",
        Problem::NoDfuSe => "This is not a firmware file.",
        Problem::OtherPlace => "This firmware is for another device.",
        Problem::CheckSum => "The file is damaged. Copy it to the card again.",
        Problem::Memory => "The memory did not keep the file. Try again.",
        Problem::NoFirmware => "There is no Coldcard firmware in this file.",
        Problem::Length => "The length in the firmware is wrong.",
        Problem::OtherDevice => match model {
            Model::Q => "This firmware is not for the Coldcard Q.",
            Model::Mk4 => "This firmware is not for the Mk4.",
        },
        Problem::UnknownKey => "This firmware is signed with an unknown key.",
        Problem::ForbidsOlder => {
            "This developer firmware would lock out the official one. That is not allowed."
        }
        Problem::Signature => "The signature is wrong. Somebody has changed this firmware.",
        Problem::NoPin => "Each part of the PIN has 2 to 6 digits.",
        Problem::OutOfTurn => "This is a mistake of the updater. Start again.",
    }
}

const _: () = assert!(BLOCK == oxivault_signer_core::PIECE);
