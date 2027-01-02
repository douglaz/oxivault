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

pub use page::{SIDE, VIEW};

use oxivault_signer_core::{Key, Refusal, Splitter, COLUMNS, ROWS};
use oxivault_signer_screen::{
    decimal, dice_counts, wrap, AddressKey, AddressPage, Choice, Code, CodePart, Color, Device,
    Event, Face, File, Files, Frame, Heard, Line, Name, NumberFor, Off, Painter, Panel, Passphrase,
    Press, Progress, ReviewAction, Secret, Size, Then, Throws, Words, LAST_INDEX, LONGEST, SIZES,
};
use page::{below_code, Page, BOTTOM, TOP};

const MOVE: &[u8] = b"Previous, Next: move";
const CHOOSE: &[u8] = b"Enter: choose";
/// Quarters of a second for each code of a series. Phones follow two codes a second well.
const TICKS: u32 = 2;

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

    /// What happens next. After five minutes without a press, it is as if the device were switched off, so that
    /// everything on the way back is wiped.
    fn event(&mut self) -> Result<Event, Off> {
        let event = self.device.wait().inspect_err(|Off| self.ticks = 0)?;
        match event {
            Event::Key(_) => self.ticks = 0,
            Event::Tick => {
                self.ticks += self.device.idle_ticks();
                if self.ticks >= LONGEST {
                    return Err(Off);
                }
            }
            _ => {}
        }
        Ok(event)
    }

    fn key(&mut self) -> Result<Press, Off> {
        loop {
            if let Event::Key(press) | Event::Repeat(press) = self.event()? {
                return Ok(press);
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

    /// A code on a white display, and a line below it, away from the corner that readers look for.
    fn code(&mut self, code: &Code<'_>, note: &[u8]) {
        /// Each square of the code has so many dots, and its border four squares.
        const DOTS: usize = 3;
        const END: usize = SIZES[0].width() * DOTS;
        const _: () = assert!(END <= SIDE);
        self.frame.fill(0, 0, SIDE, SIDE, Color::White);
        draw(self.frame, code, DOTS, 0, END);
        below_code(self.frame, note);
        self.device.show(self.frame);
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
    const COMPACT_CODES: bool = true;
    const SCANNER: [&'static str; 3] = [
        "Waking the camera.",
        "The camera does not answer",
        "Switch the device off and on, or use a card.",
    ];
    /// Of the next size a square would have two dots only.
    const SIZES: [Size; 2] = [SIZES[0]; 2];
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
        let all = decimal(rows.len() as u32);
        let mut marked = 0usize;
        loop {
            // The marked row is the last one if there are more above it than fit.
            let top = (marked + 1).saturating_sub(ROWS);
            let at = decimal(marked as u32 + 1);
            let place = Line::<30>::of(&[b"Row ", at.as_bytes(), b" of ", all.as_bytes()]);
            let place = place.unwrap_or_default();
            let note = if rows.len() > ROWS {
                place.as_bytes()
            } else {
                MOVE
            };
            let mut page = Page::new(title, [b""; ROWS], note, CHOOSE);
            for (i, row) in rows[top..].iter().take(ROWS).enumerate() {
                page.cells.row(i, row);
            }
            page.draw(self.frame);
            page.cells.mark(marked - top, self.frame);
            self.device.show(self.frame);
            match self.key()? {
                Press::Up => marked = marked.saturating_sub(1),
                Press::Down if marked + 1 < rows.len() => marked += 1,
                Press::Enter => {
                    let question = b"Forget the words?";
                    let text = "To go on with this wallet, type them again.";
                    if rows[marked] != b"Forget the words"
                        || self.sure(question, text, b"Keep them", b"Forget them")?
                    {
                        return Ok(Choice::Row(marked));
                    }
                }
                _ => {}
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

    fn words_page(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; ROWS],
        back: bool,
        then: Then,
    ) -> Result<Key, Off> {
        let enter: &[u8] = match then {
            Then::Words => b"Enter: show the words",
            Then::More => b"Enter: next page",
            Then::Typing => b"Enter: type them",
            Then::Wallet => b"Enter: go on",
        };
        let last = matches!(then, Then::Typing | Then::Wallet);
        loop {
            let note: &[u8] = if back {
                b"Previous: back"
            } else {
                b"Previous: leave"
            };
            let mut page = Page::new(title, *rows, note, enter);
            page.warns = then == Then::Words;
            self.show(&page);
            let key = match self.key()? {
                Press::Up if back => return Ok(Key::Back),
                Press::Up => {
                    let text = "The signer will forget them.";
                    if !self.sure(b"Leave these words?", text, b"Stay", b"Leave them")? {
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

    fn code_part(&mut self, part: &CodePart<'_>) -> Result<Key, Off> {
        let enter: &[u8] = if part.is_last() {
            b"Enter: all is drawn"
        } else {
            b"Enter: leave"
        };
        let title = part.title();
        loop {
            let mut page = Page::new(title.as_bytes(), [b""; ROWS], MOVE, enter);
            page.warns = true;
            page.draw(self.frame);
            part.paint(32, |x, y, width, height, dark| {
                let color = if dark { Color::Black } else { Color::White };
                self.frame.fill(39 + x, TOP + y, width, height, color);
            });
            self.device.show(self.frame);
            return Ok(match self.key()? {
                Press::Up if !part.is_first() => Key::Back,
                Press::Down if !part.is_last() => Key::Next,
                Press::Enter if part.is_last() => Key::Next,
                Press::Enter => {
                    let text = "You can begin again with its first part.";
                    if !self.sure(b"Leave the drawing?", text, b"Stay", b"Leave")? {
                        continue;
                    }
                    Key::Cancel
                }
                _ => continue,
            });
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
        // Around the code there is room for more than the four empty squares that belong to it.
        draw(frame, &code, 4, TOP, BOTTOM);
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

    /// The device paints what the camera sees into [`VIEW`].
    fn listen(&mut self, progress: &Progress) -> Result<Heard, Off> {
        let [here, total] = [progress.here, progress.total].map(|n| decimal(n as u32));
        let parts = Line::<30>::of(&[b"Read: ", here.as_bytes(), b" of ", total.as_bytes()]);
        let parts = parts.unwrap_or_default();
        let note: &[u8] = match progress {
            Progress {
                unreadable: true, ..
            } => b"Unreadable. Hold it again.",
            Progress { words: true, .. } => b"Only this camera may see it.",
            Progress { total: 0, .. } => b"Show a code to the camera.",
            _ => parts.as_bytes(),
        };
        let title: &[u8] = if progress.words {
            b"Scan the words"
        } else {
            b"Scan the QR codes"
        };
        let mut page = Page::new(title, [b""; ROWS], note, b"Enter: stop");
        page.warns = progress.unreadable;
        self.show(&page);
        loop {
            return Ok(match self.event()? {
                Event::Key(Press::Enter) => Heard::Stop,
                Event::Scanned => Heard::Code,
                Event::Unreadable => Heard::Unreadable,
                Event::ScannerMissing => Heard::Missing,
                _ => continue,
            });
        }
    }

    fn show_series(
        &mut self,
        painter: &mut Painter,
        codes: &Splitter<'_>,
        size: Size,
    ) -> Result<Result<(), Refusal>, Off> {
        let total = codes.total();
        let (mut index, mut moves) = (0, total > 1);
        if moves {
            let text = "The codes change by themselves. Previous and Next stay at one. Enter ends.";
            self.tell(b"The QR codes", false, text)?;
        }
        loop {
            let code = match painter.part(codes, index, size) {
                Ok(code) => code,
                Err(refusal) => return Ok(Err(refusal)),
            };
            let (number, count) = (decimal(index as u32 + 1), decimal(total as u32));
            let part: [&[u8]; 4] = [b"Part ", number.as_bytes(), b" of ", count.as_bytes()];
            self.code(&code, Line::<30>::of(&part).unwrap_or_default().as_bytes());
            self.device.code_drawn();
            let mut ticks = 0;
            index = loop {
                match self.event()? {
                    Event::Key(Press::Enter) => return Ok(Ok(())),
                    // Whoever looks for one code wants to stay there.
                    Event::Key(Press::Up) | Event::Repeat(Press::Up) => {
                        moves = false;
                        break (index + total - 1) % total;
                    }
                    Event::Key(Press::Down) | Event::Repeat(Press::Down) => {
                        moves = false;
                        break (index + 1) % total;
                    }
                    Event::Tick if moves => {
                        ticks += 1;
                        if ticks >= TICKS {
                            break (index + 1) % total;
                        }
                    }
                    _ => {}
                }
            };
        }
    }

    fn show_text(
        &mut self,
        painter: &mut Painter,
        text: &[u8],
    ) -> Result<Result<(), Refusal>, Off> {
        match painter.text(text) {
            Ok(code) => self.code(&code, b"Enter: go back"),
            Err(refusal) => return Ok(Err(refusal)),
        }
        while self.key()? != Press::Enter {}
        Ok(Ok(()))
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

/// A code in the middle of a white field from `top` to `bottom`, with so many dots for each square.
fn draw(frame: &mut Frame, code: &Code<'_>, dots: usize, top: usize, bottom: usize) {
    let squares = code.size.squares();
    frame.fill(0, top, SIDE, bottom - top, Color::White);
    let left = (SIDE - squares * dots) / 2;
    let top = top + (bottom - top - squares * dots) / 2;
    for y in 0..squares {
        for x in 0..squares {
            if code.dark(x, y) {
                frame.fill(left + x * dots, top + y * dots, dots, dots, Color::Black);
            }
        }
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
