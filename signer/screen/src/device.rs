//! What the hardware has to do.

use crate::{Frame, Line, Screen};

/// The name of a file, without its folder.
pub type Name = Line<64>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Press {
    /// A key with a printable ASCII character, the space among them.
    Letter(u8),
    Enter,
    Delete,
    Cancel,
    Up,
    Down,
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Key(Press),
    /// Navigation from a button that is still down. It adds no activity to the idle timer.
    Repeat(Press),
    /// The scanner has read a QR code. Its text is in [`Device::scanned`].
    Scanned,
    /// The scanner has sent something that is not a whole text. Nothing of it is kept.
    Unreadable,
    /// The scanner no longer answers.
    ScannerMissing,
    /// A quarter-second tick. A picture that moves takes its next step.
    Tick,
}

/// The device is switched off. All secrets must go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Off;

/// Why a file cannot be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileError {
    /// There is a file with this name, and it stays as it is.
    Exists,
    /// The file does not fit into the memory.
    TooLarge,
    /// There is no card.
    Missing,
    /// It is another card than before, or the file is gone.
    Changed,
    /// The card does not keep its files in a way that this device knows.
    Format,
    /// The same, but only for writing.
    OnlyReading,
    /// The FAT32 table exceeds the write budget.
    TableTooLarge,
    /// Nobody may write to the card.
    Locked,
    /// There is no place for another file.
    Full,
    /// The card cannot be read.
    Broken,
    /// What was written did not come back.
    NotWritten,
}

/// A file on the card, and where the device finds it again.
#[derive(Clone, Copy, Default)]
pub struct File {
    pub name: Name,
    pub place: u32,
}

/// The first files of the card by their names, as many as there is room for.
pub struct Files {
    files: [File; Self::MOST],
    count: usize,
    more: bool,
    wallets: bool,
}

impl Files {
    pub const MOST: usize = 64;

    #[allow(clippy::new_without_default)]
    pub const fn new() -> Self {
        const NONE: File = File {
            name: Name::new(),
            place: 0,
        };
        Files {
            files: [NONE; Self::MOST],
            count: 0,
            more: false,
            wallets: false,
        }
    }

    pub fn clear(&mut self) {
        self.count = 0;
        self.more = false;
    }

    /// Takes a file, whose place is behind those of the names before it. If there is no room, the last
    /// one falls out.
    pub fn add(&mut self, file: File) {
        let name = file.name.as_bytes();
        let known = &self.files[..self.count];
        let at = known.partition_point(|f| f.name.as_bytes() <= name);
        if self.count < Self::MOST {
            self.count += 1;
        } else {
            self.more = true;
        }
        if at < self.count {
            self.files[at..self.count].rotate_right(1);
            self.files[at] = file;
        }
    }

    pub fn all(&self) -> &[File] {
        &self.files[..self.count]
    }

    /// Whether some files of the card are not here.
    pub fn more(&self) -> bool {
        self.more
    }

    pub(crate) fn select_wallets(&mut self, wallets: bool) {
        self.wallets = wallets;
    }

    pub fn name(&self, letters: impl Iterator<Item = char> + Clone) -> Option<Name> {
        if self.wallets {
            name_with_ending(letters, &[b".wallet", b".approval", b".txt"])
        } else {
            psbt_name(letters)
        }
    }
}

const ENDING: &[u8] = b".psbt";

/// The name without the ending of a PSBT file.
pub fn stem(name: &[u8]) -> &[u8] {
    match name.split_last_chunk::<{ ENDING.len() }>() {
        Some((stem, end)) if end.eq_ignore_ascii_case(ENDING) => stem,
        _ => name,
    }
}

/// The name of a PSBT file as the screens show it, or nothing if it is another file or a hidden one. The
/// font has only printable ASCII. If the name is too long, two dots take the place of its middle.
pub fn psbt_name(letters: impl Iterator<Item = char> + Clone) -> Option<Name> {
    name_with_ending(letters, &[ENDING])
}

pub fn card_name(letters: impl Iterator<Item = char> + Clone) -> Option<Name> {
    name_with_ending(letters, &[ENDING, b".wallet", b".approval", b".txt"])
}

fn name_with_ending(
    letters: impl Iterator<Item = char> + Clone,
    endings: &[&[u8]],
) -> Option<Name> {
    /// So many letters are there before the dots and behind them.
    const FIRST: usize = 46;
    const LAST: usize = 16;
    let letters = letters.map(|letter| match letter {
        ' '..='~' => letter as u8,
        _ => b'?',
    });
    let length = letters.clone().count();
    let matches = endings.iter().any(|ending| {
        length >= ending.len()
            && letters
                .clone()
                .skip(length - ending.len())
                .zip(*ending)
                .all(|(a, b)| a.eq_ignore_ascii_case(b))
    });
    if !matches || letters.clone().next() == Some(b'.') {
        return None;
    }
    let short = length <= FIRST + 2 + LAST;
    let mut name = Name::new();
    for (i, letter) in letters.enumerate() {
        if short || i < FIRST || i >= length - LAST {
            name.push(letter);
        } else if i < FIRST + 2 {
            name.push(b'.');
        }
    }
    Some(name)
}

/// The display and the keys.
pub trait Panel {
    /// Puts a picture on the display. It stays until the next one.
    fn show(&mut self, frame: &Frame);

    /// Shows a text page using the display's layout.
    fn show_screen(&mut self, frame: &mut Frame, screen: &Screen<'_>) {
        screen.draw(frame);
        self.show(frame);
    }

    /// A physical key may mean something different in a menu than in text entry.
    fn menu_key(&self, key: Press) -> Press {
        key
    }

    /// Waits for the next event.
    fn wait(&mut self) -> Result<Event, Off>;

    /// Elapsed quarters for the idle lock, counted once per tick event.
    fn idle_ticks(&mut self) -> u32 {
        1
    }

    /// Gives a QR part its viewing time once it is on the display.
    fn code_drawn(&mut self) {}
}

/// The scanner and the card.
pub trait Device {
    /// Wakes the scanner, which reads one QR code after the other from now on. Says whether it answers.
    fn scan(&mut self) -> bool;

    /// The scanner sleeps.
    fn stop_scanning(&mut self);

    /// The text of the QR code that was read last.
    fn scanned(&self) -> &[u8];

    /// Erases the last text when the wallet closes.
    fn forget_scan(&mut self);

    /// Looks for files on the card as selected by [`Files::name`].
    fn list(&mut self, files: &mut Files) -> Result<(), FileError>;

    /// Reads a whole file of the list into the start of `memory` and gives its length.
    fn read(&mut self, file: &File, memory: &mut [u8]) -> Result<usize, FileError>;

    /// Makes a new file with these bytes, and reads it back. If it fails, no file has this name, or the
    /// card is out of reach.
    fn save(&mut self, name: &Name, bytes: &[u8]) -> Result<(), FileError>;
}
