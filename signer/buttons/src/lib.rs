//! The signer on the Maix Cube's 240 x 240 dots and its three buttons.
//!
//! Previous and Next move, and Enter takes what is marked. The last line says what Enter does. A row that
//! signs, approves, forgets or throws away is never marked when its page comes. For signing and approving see
//! [`Cube::decide`].
//!
//! The program is [`oxivault_signer_screen::run`]. [`Cube`] is what it shows and asks here.
#![no_std]
#![forbid(unsafe_code)]

mod page;
mod typing;

pub use page::SIDE;

use oxivault_signer_core::{Key, Refusal, Splitter, COLUMNS, ROWS};
use oxivault_signer_screen::{
    decimal, dice_counts, wrap, AddressKey, AddressPage, Choice, Color, Device, Event, Face, File,
    Files, Frame, Heard, Line, Name, NumberFor, Off, Painter, Panel, Passphrase, Press, Progress,
    ReviewAction, Secret, Size, Throws, Words, LAST_INDEX, LONGEST,
};
use page::{Page, BOTTOM, TOP};

const MOVE: &[u8] = b"Previous, Next: move";
const CHOOSE: &[u8] = b"Enter: choose";

pub struct Cube<'a, D> {
    device: &'a mut D,
    frame: &'a mut Frame,
    /// Quarters of a second since the last press.
    ticks: u32,
}

impl<'a, D: Panel> Cube<'a, D> {
    pub fn new(device: &'a mut D, frame: &'a mut Frame) -> Self {
        Cube {
            device,
            frame,
            ticks: 0,
        }
    }

    /// The next press. After five minutes without one, it is as if the device were switched off, so that
    /// everything on the way back is wiped.
    fn key(&mut self) -> Result<Press, Off> {
        loop {
            match self.device.wait().inspect_err(|Off| self.ticks = 0)? {
                Event::Key(press) => {
                    self.ticks = 0;
                    return Ok(press);
                }
                Event::Repeat(press) => return Ok(press),
                Event::Tick => {
                    self.ticks += self.device.idle_ticks();
                    if self.ticks >= LONGEST {
                        return Err(Off);
                    }
                }
                _ => {}
            }
        }
    }

    /// A page without a choice, which stays until something else is shown.
    pub fn note(&mut self, title: &[u8], warns: bool, text: &str, enter: &[u8]) {
        let mut page = Page::new(title, wrap(text), b"", enter);
        page.warns = warns;
        self.show(&page);
    }

    fn show(&mut self, page: &Page<'_>) {
        page.draw(self.frame);
        self.device.show(self.frame);
    }

    /// Shows a page and lets the user move the mark. `round` is for letters: from the last one, Next goes to
    /// the first. A list of rows stops at its ends.
    fn pick(&mut self, page: &Page<'_>, start: usize, round: bool) -> Result<usize, Off> {
        let count = page.cells.count();
        let mut marked = start;
        loop {
            page.draw(self.frame);
            page.cells.mark(marked, self.frame);
            self.device.show(self.frame);
            marked = match self.key()? {
                Press::Up if marked > 0 => marked - 1,
                Press::Up if round => count - 1,
                Press::Down if marked + 1 < count => marked + 1,
                Press::Down if round => 0,
                Press::Enter => return Ok(marked),
                _ => marked,
            };
        }
    }

    /// Whether the user wants what is not marked at first. Enter alone stays.
    fn sure(&mut self, title: &[u8], text: &str, stay: &[u8], go: &[u8]) -> Result<bool, Off> {
        let mut page = Page::new(title, wrap(text), MOVE, CHOOSE);
        page.cells.row(4, stay);
        page.cells.row(5, go);
        Ok(self.pick(&page, 0, false)? == 1)
    }

    fn discard(&mut self) -> Result<bool, Off> {
        let text = "What you have typed so far will be gone.";
        self.sure(b"Discard this entry?", text, b"Go on typing", b"Discard it")
    }

    /// The end of every review, and the only place that gives [`Key::Approve`]. The mark is on the way back.
    /// The row that approves lies above it, and asks once more with the row below. So it takes Previous,
    /// Enter, Next and Enter: whoever presses only two of the buttons, in whatever order, approves nothing.
    fn decide(
        &mut self,
        title: &[u8],
        rows: [&[u8]; ROWS],
        note: &[u8],
        action: ReviewAction,
    ) -> Result<Key, Off> {
        let (approve, leave, question, text, now): (&[u8], &[u8], &[u8], &str, &[u8]) = match action
        {
            ReviewAction::Sign if title == b"Sign this message?" => (
                b"Sign the message",
                b"Leave, do not sign",
                b"Sign the message?",
                "Prove control of the address. No payment.",
                b"Sign now",
            ),
            ReviewAction::Sign => (
                b"Sign the payment",
                b"Leave, do not sign",
                b"Sign the payment?",
                "The coins then go where you have read.",
                b"Sign now",
            ),
            ReviewAction::ApproveList => (
                b"Approve the list",
                b"Leave, do not approve",
                b"Approve the list?",
                "You have compared every key in it.",
                b"Approve now",
            ),
            ReviewAction::OpenWallet => (
                b"Open the wallet",
                b"Leave, do not open",
                b"Open the wallet?",
                "You have approved its list before.",
                b"Open now",
            ),
        };
        let mut page = Page::new(title, rows, note, CHOOSE);
        page.cells.row(3, approve);
        page.cells.row(4, b"Back to the pages");
        page.cells.row(5, leave);
        loop {
            return Ok(match self.pick(&page, 1, false)? {
                0 if self.sure(question, text, b"Not yet", now)? => Key::Approve,
                0 => continue,
                1 => Key::Back,
                _ => Key::Cancel,
            });
        }
    }
}

impl<D: Panel + Device> Face for Cube<'_, D> {
    type Device = D;
    const UPDATES: bool = false;
    const QR_FILES: bool = false;
    const NO_CARD: &'static str = "Put a microSD card in the slot.";
    const LOCKED: &'static str =
        "No button was pressed for five minutes. The words have been forgotten.";

    fn device(&mut self) -> &mut D {
        self.device
    }

    /// The panel keeps its picture, so the picture goes as well.
    fn wipe(&mut self) {
        *self.frame = Frame::new();
        self.device.show(self.frame);
    }

    fn was_quiet(&mut self) -> bool {
        core::mem::take(&mut self.ticks) >= LONGEST
    }

    fn switch_off(&mut self) -> Result<bool, Off> {
        self.sure(
            b"Switch off?",
            "The signer will forget the words.",
            b"Stay on",
            b"Switch off",
        )
    }

    fn tell(&mut self, title: &[u8], warns: bool, text: &str) -> Result<(), Off> {
        self.note(title, warns, text, b"Enter: go on");
        while self.key()? != Press::Enter {}
        Ok(())
    }

    fn wait_for(&mut self, text: &str) {
        self.note(b"One moment", false, text, b"");
    }

    fn choose(&mut self, title: &[u8], rows: &[&[u8]]) -> Result<Choice, Off> {
        let mut page = Page::new(title, [b""; ROWS], MOVE, CHOOSE);
        for (i, row) in rows.iter().enumerate() {
            page.cells.row(i, row);
        }
        let mut marked = 0;
        loop {
            marked = self.pick(&page, marked, false)?;
            let question = b"Forget the words?";
            let text = "To go on with this wallet, type them again.";
            if rows[marked] != b"Forget the words"
                || self.sure(question, text, b"Keep them", b"Forget them")?
            {
                return Ok(Choice::Row(marked));
            }
        }
    }

    /// The way back is the first row, above the marked one, however many files there are.
    fn choose_file(&mut self, files: &Files) -> Result<Option<File>, Off> {
        let files = files.all();
        let all = decimal(files.len() as u32);
        let mut marked = 1;
        loop {
            let top = marked / ROWS * ROWS;
            let names: [Line<COLUMNS>; ROWS] = core::array::from_fn(|i| match top + i {
                0 => Line::of(&[b"Go back"]).unwrap_or_default(),
                row => files
                    .get(row - 1)
                    .map(|file| shorten(&file.name))
                    .unwrap_or_default(),
            });
            let at = decimal(marked as u32);
            let place = Line::<30>::of(&[at.as_bytes(), b" of ", all.as_bytes()]);
            let place = place.unwrap_or_default();
            let mut page = Page::new(b"Which file?", [b""; ROWS], place.as_bytes(), CHOOSE);
            for (i, name) in names.iter().enumerate().take(files.len() + 1 - top) {
                page.cells.row(i, name.as_bytes());
            }
            page.draw(self.frame);
            page.cells.mark(marked - top, self.frame);
            self.device.show(self.frame);
            match self.key()? {
                Press::Up => marked = marked.saturating_sub(1),
                Press::Down if marked < files.len() => marked += 1,
                Press::Enter => return Ok(marked.checked_sub(1).map(|i| files[i])),
                _ => {}
            }
        }
    }

    fn enter_words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        let result = self.words(words);
        self.blank();
        result
    }

    fn enter_passphrase(&mut self, passphrase: &mut Secret<Passphrase>) -> Result<bool, Off> {
        let result = self.characters(passphrase, false);
        self.blank();
        result
    }

    fn enter_approval_name(&mut self, name: &mut Secret<Passphrase>) -> Result<bool, Off> {
        let result = self.characters(name, true);
        self.blank();
        result
    }

    fn enter_throws(&mut self, throws: &mut Secret<Throws>, minimum: usize) -> Result<bool, Off> {
        let mut marked = 0;
        loop {
            let rolls = throws.0.as_bytes();
            let [count, needed] = dice_counts(rolls.len(), minimum);
            let rows = [
                count.as_bytes(),
                needed.as_bytes(),
                &rolls[rolls.len().saturating_sub(COLUMNS)..],
                if throws.0.is_full() {
                    b"Limit reached"
                } else {
                    b"Use only a fair die."
                },
                b"",
                b"",
            ];
            let mut page = Page::new(b"Throw the dice", rows, MOVE, CHOOSE);
            page.cells.letters(4, b"123456");
            page.cells.words(5, &[b"Delete", b"Leave"]);
            if rolls.len() >= minimum {
                page.cells.words(5, &[b"Make"]);
            }
            marked = self.pick(&page, marked, true)?;
            match marked {
                digit @ 0..=5 => {
                    throws.0.push(b'1' + digit as u8);
                }
                6 => {
                    throws.0.pop();
                }
                7 => {
                    self.blank();
                    return Ok(false);
                }
                _ => {
                    self.blank();
                    return Ok(true);
                }
            }
        }
    }

    fn dice_page(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; ROWS],
        back: bool,
        last: bool,
        warns: bool,
    ) -> Result<Key, Off> {
        let enter: &[u8] = match (last, warns) {
            (_, true) => b"Enter: show the words",
            (true, _) => b"Enter: type them",
            _ => b"Enter: next page",
        };
        loop {
            let note: &[u8] = if back {
                b"Previous: back"
            } else {
                b"Previous: leave"
            };
            let mut page = Page::new(title, *rows, note, enter);
            page.warns = warns;
            self.show(&page);
            let key = match self.key()? {
                Press::Up if back => return Ok(Key::Back),
                Press::Up => {
                    let text = "These words and throws will be gone.";
                    if !self.sure(b"Leave the new words?", text, b"Stay", b"Leave them")? {
                        continue;
                    }
                    Key::Cancel
                }
                // A held button does not run past the last words.
                Press::Down if !last => return Ok(Key::Next),
                Press::Enter if !last => return Ok(Key::Next),
                Press::Enter => Key::Next,
                _ => continue,
            };
            self.blank();
            return Ok(key);
        }
    }

    fn enter_number(&mut self, field: NumberFor) -> Result<Option<u32>, Off> {
        const DELETE: usize = 10;
        const LEAVE: usize = 11;
        const DONE: usize = 12;
        let mut number = 0u64;
        let mut marked = DONE;
        loop {
            let valid = number <= LAST_INDEX as u64;
            let digits = decimal(number as u32);
            let value = Line::<COLUMNS>::of(&[b"Number: ", digits.as_bytes()]).unwrap_or_default();
            let [a, b, c]: [&[u8]; 3] = match field {
                NumberFor::WatchAccount => [
                    b"This key shows all",
                    b"payments. It cannot",
                    b"spend any coins.",
                ],
                _ => [b""; 3],
            };
            let value = if valid {
                value.as_bytes()
            } else {
                b"Number is too large"
            };
            let mut page = Page::new(field.title(), [value, a, b, c, b"", b""], MOVE, CHOOSE);
            page.warns = !valid;
            page.cells.letters(4, b"0123456789");
            page.cells.words(5, &[b"Delete", b"Leave", b"Go on"]);
            marked = self.pick(&page, marked, true)?;
            match marked {
                DELETE => number /= 10,
                LEAVE => return Ok(None),
                DONE if valid => return Ok(Some(number as u32)),
                digit if digit < DELETE && valid => number = number * 10 + digit as u64,
                _ => {}
            }
        }
    }

    fn receiving(&mut self, page: &AddressPage) -> Result<AddressKey, Off> {
        let (title, rows) = (page.title(), page.rows());
        self.show(&Page::new(
            title.as_bytes(),
            rows.each_ref().map(|row| row.as_bytes()),
            b"Previous, Next: address",
            b"Enter: more",
        ));
        loop {
            return Ok(match self.key()? {
                Press::Up if page.path.index > 0 => AddressKey::Previous,
                Press::Down if page.path.index < LAST_INDEX => AddressKey::Next,
                Press::Enter => {
                    let rows: [&[u8]; 3] = [
                        b"Show the QR code",
                        b"Type the number",
                        b"Back to the wallet",
                    ];
                    match self.choose(title.as_bytes(), &rows)? {
                        Choice::Row(0) => AddressKey::Code,
                        Choice::Row(1) => AddressKey::Index,
                        _ => AddressKey::Close,
                    }
                }
                _ => continue,
            });
        }
    }

    fn receiving_code(
        &mut self,
        painter: &mut Painter,
        page: &AddressPage,
    ) -> Result<Result<(), Refusal>, Off> {
        /// Dots for each square. Around the code there is room for more than the four empty squares that
        /// belong to it.
        const DOTS: usize = 4;
        // In capital letters a code is easier to read (BIP-173).
        let mut address = Line::<90>::new();
        for letter in page.address.as_bytes() {
            address.push(letter.to_ascii_uppercase());
        }
        let code = match painter.address(address.as_bytes()) {
            Ok(code) => code,
            Err(refusal) => return Ok(Err(refusal)),
        };
        let title = page.title();
        let frame = &mut *self.frame;
        Page::new(title.as_bytes(), [b""; ROWS], b"", b"Enter: go back").draw(frame);
        let squares = code.size.squares();
        let high = BOTTOM - TOP;
        frame.fill(0, TOP, SIDE, high, Color::White);
        let (left, top) = (
            (SIDE - squares * DOTS) / 2,
            TOP + (high - squares * DOTS) / 2,
        );
        for y in 0..squares {
            for x in 0..squares {
                if code.dark(x, y) {
                    frame.fill(left + x * DOTS, top + y * DOTS, DOTS, DOTS, Color::Black);
                }
            }
        }
        self.device.show(self.frame);
        while self.key()? != Press::Enter {}
        Ok(Ok(()))
    }

    fn review_rows(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; ROWS],
        number: usize,
        count: usize,
        action: ReviewAction,
    ) -> Result<Key, Off> {
        let last = number == count;
        let (at, all) = (decimal(number as u32), decimal(count as u32));
        let place = Line::<30>::of(&[b"Page ", at.as_bytes(), b" of ", all.as_bytes()]);
        let place = place.unwrap_or_default();
        // If the last page has room below its text, the choice stands there. Else it is a page of its own.
        if last && rows[3..].iter().all(|row| row.is_empty()) {
            return self.decide(title, *rows, place.as_bytes(), action);
        }
        loop {
            let enter: &[u8] = if last {
                b"Enter: go on"
            } else {
                b"Enter: next page"
            };
            let mut page = Page::new(title, *rows, place.as_bytes(), enter);
            page.warns = title.starts_with(b"Warning");
            self.show(&page);
            match self.key()? {
                Press::Up if number > 1 => return Ok(Key::Back),
                Press::Up => {
                    let text = match action {
                        ReviewAction::Sign => "Nothing will be signed.",
                        _ => "The shared wallet stays closed.",
                    };
                    if self.sure(b"Leave these pages?", text, b"Go on reading", b"Leave")? {
                        return Ok(Key::Cancel);
                    }
                }
                Press::Down | Press::Enter if !last => return Ok(Key::Next),
                Press::Down | Press::Enter => {
                    return self.decide(title, [b""; ROWS], place.as_bytes(), action);
                }
                _ => {}
            }
        }
    }

    fn listen(&mut self, _: &Progress) -> Result<Heard, Off> {
        Ok(Heard::Stop)
    }

    fn show_series(
        &mut self,
        _: &mut Painter,
        _: &Splitter<'_>,
        _: Size,
    ) -> Result<Result<(), Refusal>, Off> {
        Ok(Err(Refusal::CodesTooLarge))
    }

    fn show_text(&mut self, _: &mut Painter, _: &[u8]) -> Result<Result<(), Refusal>, Off> {
        Ok(Err(Refusal::CodesTooLarge))
    }

    fn saved(&mut self, name: &Name) -> Result<(), Off> {
        let mut rows = [&b""[..]; ROWS];
        for (row, part) in rows.iter_mut().zip(name.as_bytes().chunks(COLUMNS)) {
            *row = part;
        }
        self.show(&Page::new(b"Saved", rows, b"", b"Enter: go on"));
        while self.key()? != Press::Enter {}
        Ok(())
    }
}

/// If a name is too long for a row, two dots take the place of its middle.
fn shorten(name: &Name) -> Line<COLUMNS> {
    let bytes = name.as_bytes();
    let parts: [&[u8]; 3] = match bytes.len() {
        0..=COLUMNS => [bytes, b"", b""],
        length => [&bytes[..9], b"..", &bytes[length - 10..]],
    };
    Line::of(&parts).unwrap_or_default()
}
