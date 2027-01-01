//! What the program asks of the person before the device, whatever the display and the keys are like.

use crate::codes::{CodePart, Painter, Size, SIZES};
use crate::words::{Passphrase, Words};
use crate::{AddressKey, AddressPage, Device, File, Files, Name, NumberFor, Off, Secret, Throws};
use oxivault_signer_core::{Key, Page, Refusal, Splitter, ROWS};

/// What the user wants of a list.
pub enum Choice {
    Row(usize),
    Cancel,
}

/// What came while the scanner is on.
pub enum Heard {
    /// The text of a code is in [`Device::scanned`].
    Code,
    Unreadable,
    /// The scanner no longer answers.
    Missing,
    Stop,
}

/// How many parts of a file were scanned so far. `total` is 0 before the first one.
pub struct Progress {
    pub here: usize,
    pub total: usize,
    /// The last thing that the scanner sent was not a whole text.
    pub unreadable: bool,
    /// The signer waits for a code of seed words.
    pub words: bool,
}

impl Progress {
    /// What is said while a scanner that reads only text waits for a code of seed words.
    pub fn words_advice(&self) -> &'static str {
        if self.unreadable {
            "That was not readable. Only a Standard SeedQR can be read here."
        } else {
            "Hold the code to the scanner. Nobody else and no camera may see it."
        }
    }
}

/// Where the way on leads from a page with secret words.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Then {
    /// This page only warns. The words come next.
    Words,
    More,
    Typing,
    Wallet,
}

#[derive(Clone, Copy)]
pub enum ReviewAction {
    Sign,
    ApproveList,
    OpenWallet,
}

/// Each function shows a page and returns when the user is done with it. [`Off`] means that all secrets
/// must go.
pub trait Face {
    type Device: Device;
    /// Whether the menus lead to the installation of another firmware.
    const UPDATES: bool;
    /// Whether files may come and go as QR codes.
    const QR_FILES: bool = true;
    /// Whether the bytes of a code come as they are, so that a CompactSeedQR may be read.
    const COMPACT_CODES: bool = false;
    /// What reads the codes: what is said while it wakes, and the title and the text if it does not answer.
    const SCANNER: [&'static str; 3] = [
        "Waking the scanner.",
        "The scanner",
        "It does not answer. Switch the device off and on, or use a card.",
    ];
    /// The codes of a series that is shown: of the first size if they are not too many, else of the second.
    const SIZES: [Size; 2] = SIZES;
    /// What is said if there is no card.
    const NO_CARD: &'static str;
    /// What is said after five minutes without anybody.
    const LOCKED: &'static str;

    fn device(&mut self) -> &mut Self::Device;
    /// Clears the drawing frame.
    fn wipe(&mut self);
    /// Erases a secret page from the glass as well as from the drawing frame.
    fn blank(&mut self) {
        self.wipe();
    }
    /// Whether the last [`Off`] came because nobody was there for a while.
    fn was_quiet(&mut self) -> bool;

    /// Returns false if the user goes back from the switch-off page.
    fn switch_off(&mut self) -> Result<bool, Off> {
        Ok(true)
    }

    /// A message.
    fn tell(&mut self, title: &[u8], warns: bool, text: &str) -> Result<(), Off>;
    /// Says what goes on while nobody looks at the user.
    fn wait_for(&mut self, text: &str);
    fn choose(&mut self, title: &[u8], rows: &[&[u8]]) -> Result<Choice, Off>;
    fn choose_file(&mut self, files: &Files) -> Result<Option<File>, Off>;
    /// Says whether the user has finished, or wants to leave.
    fn enter_words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off>;
    /// The same.
    fn enter_passphrase(&mut self, passphrase: &mut Secret<Passphrase>) -> Result<bool, Off>;
    fn enter_approval_name(&mut self, name: &mut Secret<Passphrase>) -> Result<bool, Off>;
    fn enter_throws(&mut self, throws: &mut Secret<Throws>, minimum: usize) -> Result<bool, Off>;
    fn words_page(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; ROWS],
        back: bool,
        then: Then,
    ) -> Result<Key, Off>;
    /// Large squares that the user draws on paper. [`Key::Next`] on the last part means that all is drawn.
    fn code_part(&mut self, part: &CodePart<'_>) -> Result<Key, Off>;
    /// An account or address number below 2^31.
    fn enter_number(&mut self, field: NumberFor) -> Result<Option<u32>, Off>;
    fn receiving(&mut self, page: &AddressPage) -> Result<AddressKey, Off>;
    /// The code and the full text of the same receiving address.
    fn receiving_code(
        &mut self,
        painter: &mut Painter,
        page: &AddressPage,
    ) -> Result<Result<(), Refusal>, Off>;
    fn listen(&mut self, progress: &Progress) -> Result<Heard, Off>;
    /// Page `number` of `count` of the review, and what the user does with it.
    fn review(
        &mut self,
        page: &Page,
        number: usize,
        count: usize,
        action: ReviewAction,
    ) -> Result<Key, Off> {
        self.review_rows(
            page.title.as_bytes(),
            &page.rows.each_ref().map(|row| row.as_bytes()),
            number,
            count,
            action,
        )
    }
    fn review_rows(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; ROWS],
        number: usize,
        count: usize,
        action: ReviewAction,
    ) -> Result<Key, Off>;
    /// One QR code after the other, again and again, until the user has enough.
    fn show_series(
        &mut self,
        painter: &mut Painter,
        codes: &Splitter<'_>,
        size: Size,
    ) -> Result<Result<(), Refusal>, Off>;
    /// One QR code with this text.
    fn show_text(&mut self, painter: &mut Painter, text: &[u8])
        -> Result<Result<(), Refusal>, Off>;
    /// The name of a file that is on the card now.
    fn saved(&mut self, name: &Name) -> Result<(), Off>;
}
