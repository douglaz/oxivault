//! The pages, but for those where the words and the passphrase are typed and those with QR codes.

use crate::finger::{Finger, Fingers};
use crate::paint::*;
use crate::{Event, Glass};
use oxivault_signer_core::{Key, Refusal, Splitter, ROWS};
use oxivault_signer_screen::{
    decimal, dice_counts, wrap, AddressKey, AddressPage, Choice, CodePart, Device, Face, File,
    Files, Heard, Line, Name, NumberFor, Off, Painter, Passphrase, Progress, ReviewAction, Secret,
    Size, Then, Throws, Words, LAST_INDEX, LONGEST,
};

/// The display under the hands of the user.
pub struct Touch<'a, G> {
    pub(crate) glass: &'a mut G,
    finger: Finger,
    /// Quarters of a second since something touched the glass.
    ticks: u32,
    /// The page for scanning is shown, so only its text changes.
    listening: bool,
}

/// What a page waits for.
pub(crate) enum Input {
    /// The number of a button.
    Button(usize),
    Scanned,
    Unreadable,
    ScannerMissing,
    Tick,
}

/// Where the first row of text begins, and how far it is to the next one.
pub(crate) const TOP: usize = 72;
const ROW: usize = 60;
const TITLE_HEIGHT: usize = 56;

impl<'a, G: Glass + Device> Touch<'a, G> {
    pub fn new(glass: &'a mut G) -> Self {
        Touch {
            glass,
            finger: Finger::new(),
            ticks: 0,
            listening: false,
        }
    }

    /// Begins a new page. The old picture is overwritten before anything else, and a finger that is still
    /// down does not touch the new one.
    pub(crate) fn page(&mut self, title: &[u8], warns: bool) {
        self.wipe();
        self.finger = Finger::new();
        self.listening = false;
        self.title(title, warns);
    }

    pub(crate) fn title(&mut self, title: &[u8], warns: bool) {
        let color = if warns { AMBER } else { SILVER };
        self.glass.fill(Area::new(0, 0, WIDTH, TITLE_HEIGHT), color);
        SMALL.write(self.glass, EDGE + GAP, 12, title, BLACK);
    }

    /// A page without buttons, which stays until something else is shown.
    pub fn note(&mut self, title: &[u8], warns: bool, text: &str) {
        self.page(title, warns);
        self.rows(&wrap(text));
    }

    fn rows(&mut self, rows: &[&[u8]]) {
        for (i, row) in rows.iter().enumerate() {
            BIG.write(self.glass, EDGE, TOP + i * ROW, row, WHITE);
        }
    }

    /// The next event of a page with these buttons.
    pub(crate) fn input(&mut self, buttons: &Buttons<'_>) -> Result<Input, Off> {
        loop {
            match self.glass.wait().inspect_err(|Off| self.ticks = 0)? {
                Event::Scanned => return Ok(Input::Scanned),
                Event::Unreadable => return Ok(Input::Unreadable),
                Event::ScannerMissing => return Ok(Input::ScannerMissing),
                Event::Tick => {
                    self.ticks += self.glass.idle_ticks();
                    if self.ticks >= LONGEST {
                        return Err(Off);
                    }
                    return Ok(Input::Tick);
                }
                Event::Fingers(fingers) => {
                    // Something that lies on the glass all the time is nobody.
                    if self.finger.is_up() && fingers != Fingers::None {
                        self.ticks = 0;
                        self.glass.touched();
                    }
                    let before = self.finger.held();
                    let chosen = self.finger.feel(fingers, |x, y| buttons.at(x, y));
                    let after = self.finger.held();
                    if before != after {
                        for (button, held) in [(before, false), (after, true)] {
                            if let Some(button) = button {
                                buttons.all()[button].draw(self.glass, held);
                            }
                        }
                    }
                    if let Some(button) = chosen {
                        return Ok(Input::Button(button));
                    }
                }
            }
        }
    }

    /// Draws the buttons of a page that goes on, one of which may be held.
    pub(crate) fn draw(&mut self, buttons: &Buttons<'_>) {
        for (i, button) in buttons.all().iter().enumerate() {
            button.draw(self.glass, self.finger.held() == Some(i));
        }
    }

    /// The button that the user chooses.
    pub(crate) fn pick(&mut self, buttons: &Buttons<'_>) -> Result<usize, Off> {
        loop {
            if let Input::Button(button) = self.input(buttons)? {
                return Ok(button);
            }
        }
    }

    /// The buttons below pages with secrets.
    fn turn(&mut self, back: bool, next: &[u8]) -> Result<Key, Off> {
        let mut buttons = Buttons::new();
        let place = |i| Area::beside(i, 3, LAST, HIGH);
        buttons.add(place(0), b"Cancel", Look::Plain);
        let look = if back { Look::Plain } else { Look::Off };
        buttons.add(place(1), b"Back", look);
        buttons.add(place(2), next, Look::Main);
        self.draw(&buttons);
        Ok([Key::Cancel, Key::Back, Key::Next][self.pick(&buttons)?])
    }

    /// Draws the only button of a page and waits for it.
    fn go_on(&mut self) -> Result<(), Off> {
        let mut buttons = Buttons::new();
        buttons.add(Area::beside(0, 1, LAST, HIGH), b"Go on", Look::Main);
        buttons.draw(self.glass);
        self.pick(&buttons).map(|_| ())
    }
}

impl<G: Glass + Device> Face for Touch<'_, G> {
    type Device = G;
    const UPDATES: bool = false;
    const NO_CARD: &'static str = "There is no card in the slot.";
    const LOCKED: &'static str =
        "Nobody touched the screen for five minutes, so the words are forgotten.";

    fn device(&mut self) -> &mut G {
        self.glass
    }

    fn wipe(&mut self) {
        self.glass.fill(Area::ALL, BLACK);
    }

    fn was_quiet(&mut self) -> bool {
        core::mem::take(&mut self.ticks) >= LONGEST
    }

    fn tell(&mut self, title: &[u8], warns: bool, text: &str) -> Result<(), Off> {
        self.note(title, warns, text);
        self.go_on()
    }

    fn wait_for(&mut self, text: &str) {
        self.note(b"One moment", false, text);
    }

    fn choose(&mut self, title: &[u8], rows: &[&[u8]]) -> Result<Choice, Off> {
        self.page(title, false);
        let mut buttons = Buttons::new();
        // Many rows stand closer together.
        let gap = if rows.len() > 6 { GAP / 2 } else { 3 * GAP };
        for (i, row) in rows.iter().enumerate() {
            let area = Area::beside(0, 1, TOP + GAP + i * (HIGH + gap), HIGH);
            buttons.add(area, row, Look::Plain);
        }
        buttons.draw(self.glass);
        self.pick(&buttons).map(Choice::Row)
    }

    fn choose_file(&mut self, files: &Files) -> Result<Option<File>, Off> {
        const LISTED: usize = 5;
        const HEIGHT: usize = 112;
        let files = files.all();
        let mut top = 0;
        loop {
            self.page(b"Which file?", false);
            let mut buttons = Buttons::new();
            let shown = &files[top..files.len().min(top + LISTED)];
            for (i, file) in shown.iter().enumerate() {
                let area = Area::beside(0, 1, TOP + i * (HEIGHT + GAP), HEIGHT);
                buttons.add(area, file.name.as_bytes(), Look::Listed);
            }
            let cancel = buttons.add(Area::beside(0, 3, LAST, HIGH), b"Cancel", Look::Plain);
            let (more, less) = (top + LISTED < files.len(), top > 0);
            let look = |on| if on { Look::Plain } else { Look::Off };
            let up = buttons.add(Area::beside(1, 3, LAST, HIGH), b"Up", look(less));
            buttons.add(Area::beside(2, 3, LAST, HIGH), b"Down", look(more));
            buttons.draw(self.glass);
            let [first, last, all] = [top + 1, top + shown.len(), files.len()];
            let [first, last, all] = [first, last, all].map(|n| decimal(n as u32));
            let text: [&[u8]; 5] = [
                first.as_bytes(),
                b" to ",
                last.as_bytes(),
                b" of ",
                all.as_bytes(),
            ];
            let text = Line::<21>::of(&text).unwrap_or_default();
            SMALL.write(self.glass, EDGE + GAP, 670, text.as_bytes(), SILVER);
            match self.pick(&buttons)? {
                i if i < shown.len() => return Ok(Some(shown[i])),
                i if i == cancel => return Ok(None),
                i if i == up => top -= LISTED,
                _ => top += LISTED,
            }
        }
    }

    fn enter_words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        self.words(words)
    }

    fn enter_passphrase(&mut self, passphrase: &mut Secret<Passphrase>) -> Result<bool, Off> {
        self.passphrase(passphrase, false)
    }

    fn enter_approval_name(&mut self, name: &mut Secret<Passphrase>) -> Result<bool, Off> {
        self.passphrase(name, true)
    }

    fn enter_throws(&mut self, throws: &mut Secret<Throws>, minimum: usize) -> Result<bool, Off> {
        self.page(b"Throw the dice", false);
        let look = |on| if on { Look::Plain } else { Look::Off };
        loop {
            let rolls = throws.0.as_bytes();
            let [count, needed] = dice_counts(rolls.len(), minimum);
            self.glass.fill(Area::new(0, TOP, WIDTH, 5 * ROW), BLACK);
            self.rows(&[
                count.as_bytes(),
                needed.as_bytes(),
                b"Recent throws:",
                &rolls[rolls.len().saturating_sub(8)..],
                if throws.0.is_full() {
                    b"Limit reached"
                } else {
                    b"Use only a fair die."
                },
            ]);
            let mut buttons = Buttons::new();
            for (i, digit) in b"123456".chunks(1).enumerate() {
                let area = Area::beside(i % 3, 3, 396 + i / 3 * (HIGH + GAP), HIGH);
                buttons.add(area, digit, look(!throws.0.is_full()));
            }
            let last = |i| Area::beside(i, 3, LAST, HIGH);
            let cancel = buttons.add(last(0), b"Cancel", Look::Plain);
            let delete = buttons.add(last(1), b"Delete", look(!rolls.is_empty()));
            let ready = if rolls.len() >= minimum {
                Look::Main
            } else {
                Look::Off
            };
            let done = buttons.add(last(2), b"Make", ready);
            self.draw(&buttons);
            match self.pick(&buttons)? {
                i if i == cancel => return Ok(false),
                i if i == done => return Ok(true),
                i if i == delete => {
                    throws.0.pop();
                }
                i => {
                    throws.0.push(b'1' + i as u8);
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
        self.page(title, then == Then::Words);
        self.rows(rows);
        let next: &[u8] = match then {
            Then::Words => b"Show",
            Then::More => b"Next",
            Then::Typing => b"Type",
            Then::Wallet => b"Go on",
        };
        self.turn(back, next)
    }

    fn code_part(&mut self, part: &CodePart<'_>) -> Result<Key, Off> {
        self.page(part.title().as_bytes(), true);
        part.paint(92, |x, y, width, height, dark| {
            let color = if dark { BLACK } else { WHITE };
            self.glass
                .fill(Area::new(EDGE + 1 + x, TOP + y, width, height), color);
        });
        self.turn(
            !part.is_first(),
            if part.is_last() { b"Done" } else { b"Next" },
        )
    }

    fn enter_number(&mut self, field: NumberFor) -> Result<Option<u32>, Off> {
        let mut number = 0u64;
        self.page(field.title(), false);
        if matches!(field, NumberFor::WatchAccount) {
            for (i, row) in wrap("Who gets it can see all payments, but cannot spend.")
                .iter()
                .enumerate()
            {
                BIG.write(self.glass, EDGE, TOP + i * 52, row, WHITE);
            }
        }
        let label = Line::<24>::of(&[field.label(), b":"]).unwrap_or_default();
        SMALL.write(self.glass, EDGE, 240, label.as_bytes(), SILVER);
        let mut buttons = Buttons::new();
        for (i, digit) in b"1234567890".chunks(1).enumerate() {
            // The 0 is in the middle of the last row.
            let place = if i == 9 { 10 } else { i };
            let y = 336 + place / 3 * (HIGH + GAP);
            buttons.add(Area::beside(place % 3, 3, y, HIGH), digit, Look::Plain);
        }
        let cancel = buttons.add(Area::beside(0, 3, LAST, HIGH), b"Cancel", Look::Plain);
        let delete = buttons.add(Area::beside(1, 3, LAST, HIGH), b"Delete", Look::Plain);
        let done = buttons.add(Area::beside(2, 3, LAST, HIGH), b"Go on", Look::Main);
        buttons.draw(self.glass);
        loop {
            self.glass.fill(Area::new(0, 276, WIDTH, 52), BLACK);
            let valid = number <= LAST_INDEX as u64;
            let digits = decimal(number as u32);
            let (text, color): (&[u8], _) = if valid {
                (digits.as_bytes(), WHITE)
            } else {
                (b"Number is too large", AMBER)
            };
            BIG.write(self.glass, EDGE, 276, text, color);
            match self.pick(&buttons)? {
                i if i == cancel => return Ok(None),
                i if i == delete => number /= 10,
                i if valid && i == done => return Ok(Some(number as u32)),
                i if valid => number = number * 10 + (i as u64 + 1) % 10,
                _ => {}
            }
        }
    }

    fn receiving(&mut self, page: &AddressPage) -> Result<AddressKey, Off> {
        self.page(page.title().as_bytes(), false);
        self.rows(&page.rows().each_ref().map(|row| row.as_bytes()));
        let mut buttons = Buttons::new();
        let here = LAST - HIGH - GAP;
        let previous = buttons.add(
            Area::beside(0, 3, here, HIGH),
            b"Previous",
            if page.path.index > 0 {
                Look::Plain
            } else {
                Look::Off
            },
        );
        let index = buttons.add(Area::beside(1, 3, here, HIGH), b"Index", Look::Plain);
        let next = buttons.add(
            Area::beside(2, 3, here, HIGH),
            b"Next",
            if page.path.index < LAST_INDEX {
                Look::Main
            } else {
                Look::Off
            },
        );
        let code = buttons.add(Area::beside(1, 2, LAST, HIGH), b"QR code", Look::Plain);
        buttons.add(Area::beside(0, 2, LAST, HIGH), b"Wallet", Look::Plain);
        buttons.draw(self.glass);
        Ok(match self.pick(&buttons)? {
            i if i == previous => AddressKey::Previous,
            i if i == index => AddressKey::Index,
            i if i == next => AddressKey::Next,
            i if i == code => AddressKey::Code,
            _ => AddressKey::Close,
        })
    }

    fn receiving_code(
        &mut self,
        painter: &mut Painter,
        page: &AddressPage,
    ) -> Result<Result<(), Refusal>, Off> {
        self.address_code(painter, page)
    }

    fn listen(&mut self, progress: &Progress) -> Result<Heard, Off> {
        let title: &[u8] = if progress.words {
            b"Scan the words"
        } else {
            b"Scan the QR codes"
        };
        let mut buttons = Buttons::new();
        buttons.add(Area::beside(0, 1, LAST, HIGH), b"Stop", Look::Plain);
        // The codes come faster than a finger is lifted.
        if self.listening {
            self.title(title, progress.unreadable);
            self.glass.fill(Area::new(0, TOP, WIDTH, LAST - TOP), BLACK);
        } else {
            self.page(title, progress.unreadable);
            buttons.draw(self.glass);
            self.listening = true;
        }
        let [here, total] = [progress.here, progress.total].map(|n| decimal(n as u32));
        let parts = Line::<21>::of(&[here.as_bytes(), b" of ", total.as_bytes()]);
        let parts = parts.unwrap_or_default();
        self.rows(&wrap(if progress.words {
            progress.words_advice()
        } else if progress.unreadable {
            "That was not readable as a whole. Hold the code there again."
        } else {
            "Hold the QR codes in front of the scanner, in any order."
        }));
        if progress.total > 0 {
            BIG.write(self.glass, EDGE, 480, b"Parts read:", WHITE);
            BIG.write(self.glass, EDGE, 540, parts.as_bytes(), WHITE);
        }
        loop {
            match self.input(&buttons)? {
                Input::Button(_) => return Ok(Heard::Stop),
                Input::Scanned => return Ok(Heard::Code),
                Input::Unreadable => return Ok(Heard::Unreadable),
                Input::ScannerMissing => return Ok(Heard::Missing),
                Input::Tick => {}
            }
        }
    }

    /// Not a part of its caller, which holds the whole session on the stack.
    #[inline(never)]
    fn review_rows(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; ROWS],
        number: usize,
        count: usize,
        action: ReviewAction,
    ) -> Result<Key, Off> {
        self.page(title, title.starts_with(b"Warning"));
        self.rows(rows);
        let (at, all) = (decimal(number as u32), decimal(count as u32));
        let text: [&[u8]; 4] = [b"Page ", at.as_bytes(), b" of ", all.as_bytes()];
        let text = Line::<31>::of(&text).unwrap_or_default();
        SMALL.write(self.glass, EDGE, 648, text.as_bytes(), SILVER);
        let mut buttons = Buttons::new();
        let mut keys = [Key::Cancel; 3];
        let mut add = |area, label, look, key| keys[buttons.add(area, label, look)] = key;
        let place = |i| Area::beside(i, 3, LAST, HIGH);
        add(place(1), &b"Cancel"[..], Look::Plain, Key::Cancel);
        if number > 1 {
            add(place(0), b"Back", Look::Plain, Key::Back);
        }
        if number < count {
            add(place(2), b"Next", Look::Main, Key::Next);
        } else {
            // Nothing is where *Next* was, and the hand has to move to sign.
            let area = Area::new(EDGE, 500, 300, HIGH + 16);
            let label: &[u8] = match action {
                ReviewAction::Sign => b"Sign",
                ReviewAction::ApproveList => b"Approve",
                ReviewAction::OpenWallet => b"Open",
            };
            add(area, label, Look::Sign, Key::Approve);
        }
        buttons.draw(self.glass);
        self.pick(&buttons).map(|i| keys[i])
    }

    fn show_series(
        &mut self,
        painter: &mut Painter,
        codes: &Splitter<'_>,
        size: Size,
    ) -> Result<Result<(), Refusal>, Off> {
        self.series(painter, codes, size)
    }

    fn show_text(
        &mut self,
        painter: &mut Painter,
        text: &[u8],
    ) -> Result<Result<(), Refusal>, Off> {
        self.text(painter, text)
    }

    fn saved(&mut self, name: &Name) -> Result<(), Off> {
        self.page(b"Saved", false);
        for (i, part) in name.as_bytes().chunks(21).enumerate() {
            BIG.write(self.glass, EDGE, TOP + i * ROW, part, WHITE);
        }
        self.go_on()
    }
}
