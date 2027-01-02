//! The program on a display of 320x240 with a keyboard.

use crate::app::run;
use crate::codes::{Code, CodePart, Painter, Size, SIZES};
use crate::face::{Choice, Face, Heard, Progress, ReviewAction, Then};
use crate::line::decimal;
use crate::quiet::Quiet;
use crate::ui::{wrap, Screen, Ui};
use crate::words::{enter_passphrase, enter_words, Passphrase, Words};
use crate::{
    dice_counts, AddressKey, AddressPage, Color, Device, End, Event, File, Files, Frame, Line,
    Memory, Name, NumberFor, Off, Panel, Press, Secret, Throws, HEIGHT, KEYS_AT, LAST_INDEX, TITLE,
    WIDTH,
};
use oxivault_signer_core::{Curve, Key, Refusal, Splitter, ROWS};

/// The program, drawn into this frame.
pub fn run_with_keys<C: Curve, D: Panel + Device>(
    curve: &C,
    device: &mut D,
    frame: &mut Frame,
    memory: Memory<'_>,
) -> End {
    let mut ui = Ui {
        device: &mut Quiet::new(device),
        frame,
    };
    run(curve, &mut ui, memory)
}

impl<D: Panel + Device> Face for Ui<'_, Quiet<'_, D>> {
    type Device = D;
    const UPDATES: bool = true;
    const NO_CARD: &'static str = "There is no card in the upper slot.";
    const LOCKED: &'static str =
        "Nobody pressed a key for five minutes, so the words are forgotten.";

    fn device(&mut self) -> &mut D {
        self.device.device()
    }

    fn wipe(&mut self) {
        *self.frame = Frame::new();
    }

    fn blank(&mut self) {
        self.wipe();
        self.device.show(self.frame);
    }

    fn was_quiet(&mut self) -> bool {
        self.device.was_quiet()
    }

    fn tell(&mut self, title: &[u8], warns: bool, text: &str) -> Result<(), Off> {
        Ui::tell(self, title, warns, text)
    }

    fn wait_for(&mut self, text: &str) {
        Ui::wait_for(self, text);
    }

    fn choose(&mut self, title: &[u8], rows: &[&[u8]]) -> Result<Choice, Off> {
        Ui::choose(self, title, rows)
    }

    fn choose_file(&mut self, files: &Files) -> Result<Option<File>, Off> {
        const LISTED: usize = 6;
        let files = files.all();
        let mut chosen = 0;
        loop {
            let top = chosen - chosen % LISTED;
            let rows: [Line<21>; LISTED] = core::array::from_fn(|i| {
                let file = files.get(top + i);
                file.map(|file| shorten(&file.name)).unwrap_or_default()
            });
            self.show(&Screen {
                title: b"Which file?",
                rows: rows.each_ref().map(|row| row.as_bytes()),
                chosen: Some(chosen - top),
                left: b"Up, Down",
                right: b"Enter: choose",
                ..Screen::default()
            });
            match self.menu_key()? {
                Press::Up => chosen = chosen.saturating_sub(1),
                Press::Down if chosen + 1 < files.len() => chosen += 1,
                Press::Enter => return Ok(Some(files[chosen])),
                Press::Cancel => return Ok(None),
                _ => {}
            }
        }
    }

    fn enter_words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        enter_words(self, words)
    }

    fn enter_passphrase(&mut self, passphrase: &mut Secret<Passphrase>) -> Result<bool, Off> {
        enter_passphrase(self, passphrase, false)
    }

    fn enter_approval_name(&mut self, name: &mut Secret<Passphrase>) -> Result<bool, Off> {
        enter_passphrase(self, name, true)
    }

    fn enter_throws(&mut self, throws: &mut Secret<Throws>, minimum: usize) -> Result<bool, Off> {
        loop {
            let rolls = throws.0.as_bytes();
            let [count, needed] = dice_counts(rolls.len(), minimum);
            let enough = rolls.len() >= minimum;
            self.show(&Screen {
                title: b"Throw the dice",
                rows: [
                    count.as_bytes(),
                    needed.as_bytes(),
                    b"Recent throws:",
                    &rolls[rolls.len().saturating_sub(8)..],
                    b"Use only a fair die.",
                    if throws.0.is_full() {
                        b"Limit reached"
                    } else {
                        b"Keys 1 to 6"
                    },
                ],
                left: if rolls.is_empty() { b"" } else { b"Delete" },
                right: if enough { b"Enter: make words" } else { b"" },
                ..Screen::default()
            });
            match self.key()? {
                Press::Letter(digit @ b'1'..=b'6') => {
                    throws.0.push(digit);
                }
                Press::Delete => {
                    throws.0.pop();
                }
                Press::Enter if enough => return Ok(true),
                Press::Cancel => return Ok(false),
                _ => {}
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
        self.show(&Screen {
            title,
            rows: *rows,
            warns: then == Then::Words,
            left: if back { b"Up: back" } else { b"" },
            right: match then {
                Then::Words => b"Enter: show",
                Then::More => b"Down: more",
                Then::Typing => b"Enter: type",
                Then::Wallet => b"Enter: go on",
            },
            ..Screen::default()
        });
        let last = matches!(then, Then::Typing | Then::Wallet);
        loop {
            match self.key()? {
                Press::Cancel => return Ok(Key::Cancel),
                Press::Up | Press::Left if back => return Ok(Key::Back),
                Press::Down | Press::Right if !last => return Ok(Key::Next),
                Press::Enter => return Ok(Key::Next),
                _ => {}
            }
        }
    }

    fn code_part(&mut self, part: &CodePart<'_>) -> Result<Key, Off> {
        let title = part.title();
        let screen = Screen {
            title: title.as_bytes(),
            warns: true,
            left: b"Cancel: leave",
            right: if part.is_last() {
                b"Enter: done"
            } else {
                b"Enter: next"
            },
            ..Screen::default()
        };
        screen.draw(self.frame);
        part.paint(38, |x, y, width, height, dark| {
            let color = if dark { Color::Black } else { Color::White };
            self.frame.fill(64 + x, 24 + y, width, height, color);
        });
        self.device.show(self.frame);
        loop {
            return Ok(match self.key()? {
                Press::Cancel => Key::Cancel,
                Press::Up | Press::Left if !part.is_first() => Key::Back,
                Press::Down | Press::Right if !part.is_last() => Key::Next,
                Press::Enter => Key::Next,
                _ => continue,
            });
        }
    }

    fn enter_number(&mut self, field: NumberFor) -> Result<Option<u32>, Off> {
        let mut number = 0u64;
        let advice: [&[u8]; 3] = match field {
            NumberFor::WatchAccount => [
                b"Who gets it can see",
                b"all payments, but",
                b"cannot spend.",
            ],
            _ => [b"", b"", b""],
        };
        loop {
            let valid = number <= LAST_INDEX as u64;
            let digits = decimal(number as u32);
            let [a, b, c] = advice;
            self.show(&Screen {
                title: field.title(),
                warns: !valid,
                rows: [
                    field.label(),
                    if valid {
                        digits.as_bytes()
                    } else {
                        b"Number is too large"
                    },
                    b"",
                    a,
                    b,
                    c,
                ],
                left: if valid { b"Type a number" } else { b"" },
                right: if valid {
                    b"Enter: go on"
                } else {
                    b"Delete to fix"
                },
                ..Screen::default()
            });
            match self.key()? {
                Press::Letter(digit @ b'0'..=b'9') if valid => {
                    number = number * 10 + (digit - b'0') as u64;
                }
                Press::Delete => number /= 10,
                Press::Cancel => return Ok(None),
                Press::Enter if valid => return Ok(Some(number as u32)),
                _ => {}
            }
        }
    }

    fn receiving(&mut self, page: &AddressPage) -> Result<AddressKey, Off> {
        self.show(&Screen {
            title: page.title().as_bytes(),
            rows: page.rows().each_ref().map(|row| row.as_bytes()),
            left: b"< >  I: index",
            right: b"Q: QR",
            ..Screen::default()
        });
        loop {
            let key = match self.key()? {
                Press::Left | Press::Up if page.path.index > 0 => AddressKey::Previous,
                Press::Right | Press::Down if page.path.index < LAST_INDEX => AddressKey::Next,
                Press::Letter(b'i' | b'I') => AddressKey::Index,
                Press::Letter(b'q' | b'Q') => AddressKey::Code,
                Press::Cancel => AddressKey::Close,
                _ => continue,
            };
            return Ok(key);
        }
    }

    fn receiving_code(
        &mut self,
        painter: &mut Painter,
        page: &AddressPage,
    ) -> Result<Result<(), Refusal>, Off> {
        let code = match painter.address(page.address.as_bytes()) {
            Ok(code) => code,
            Err(refusal) => return Ok(Err(refusal)),
        };
        self.frame.fill(0, 0, WIDTH, HEIGHT, Color::Black);
        draw_code(&code, self.frame, code.size.width() * 3, 3);
        let (x, top) = ADDRESS_QR_TEXT_AT;
        for (i, row) in page.groups(12).iter().enumerate() {
            self.frame.write(
                x,
                top + i * TITLE.height,
                &TITLE,
                row.as_bytes(),
                Color::White,
            );
        }
        self.frame
            .write(KEYS_AT.0, KEYS_AT.1, &TITLE, b"Enter: back", Color::Gray);
        self.device.show(self.frame);
        while !matches!(self.key()?, Press::Enter | Press::Cancel) {}
        Ok(Ok(()))
    }

    fn listen(&mut self, progress: &Progress) -> Result<Heard, Off> {
        let total = progress.total;
        let here = decimal(progress.here as u32);
        let all = decimal(total as u32);
        let count = Line::<21>::of(&[here.as_bytes(), b" of ", all.as_bytes()]);
        let count = count.unwrap_or_default();
        let [a, b, c]: [&[u8]; 3] = if progress.unreadable {
            [
                b"That was not readable",
                b"as a whole. Hold the",
                b"code there again.",
            ]
        } else {
            [b"Hold the scanner to", b"the QR codes, in any", b"order."]
        };
        let [d, e]: [&[u8]; 2] = match total {
            0 => [b"", b""],
            _ => [b"Parts read:", count.as_bytes()],
        };
        let (title, rows): (&[u8], _) = if progress.words {
            (b"Scan the words", wrap(progress.words_advice()))
        } else {
            (b"Scan the QR codes", [a, b, c, b"", d, e])
        };
        self.show(&Screen {
            title,
            warns: progress.unreadable,
            rows,
            left: b"Cancel: stop",
            ..Screen::default()
        });
        loop {
            match self.device.wait()? {
                Event::Scanned => return Ok(Heard::Code),
                Event::Unreadable => return Ok(Heard::Unreadable),
                Event::Key(Press::Cancel) => return Ok(Heard::Stop),
                _ => {}
            }
        }
    }

    fn review_rows(
        &mut self,
        title: &[u8],
        rows: &[&[u8]; ROWS],
        number: usize,
        count: usize,
        action: ReviewAction,
    ) -> Result<Key, Off> {
        let (first, last) = (number == 1, number == count);
        let (number, count) = (decimal(number as u32), decimal(count as u32));
        self.show(&Screen {
            title,
            warns: title.starts_with(b"Warning"),
            rows: *rows,
            chosen: None,
            left: Line::<21>::of(&[number.as_bytes(), b"/", count.as_bytes()])
                .unwrap_or_default()
                .as_bytes(),
            right: match (first, last, action) {
                (_, true, ReviewAction::Sign) => b"< back  Y: sign",
                (_, true, ReviewAction::ApproveList) => b"< back  Y: approve",
                (_, true, ReviewAction::OpenWallet) => b"Y: open",
                (true, _, _) => b"next >",
                _ => b"< back  next >",
            },
        });
        loop {
            return Ok(match self.key()? {
                Press::Right | Press::Down | Press::Enter => Key::Next,
                Press::Left | Press::Up | Press::Delete => Key::Back,
                Press::Letter(b'y' | b'Y') if last => Key::Approve,
                Press::Cancel => Key::Cancel,
                Press::Letter(_) => continue,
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
        let mut index = 0;
        loop {
            match painter.part(codes, index, size) {
                Ok(code) => draw(&code, self.frame),
                Err(refusal) => return Ok(Err(refusal)),
            }
            let (number, count) = (decimal(index as u32 + 1), decimal(total as u32));
            let rows: [&[u8]; 7] = [
                b"Part",
                number.as_bytes(),
                b"of",
                count.as_bytes(),
                b"",
                b"Enter",
                b"ends",
            ];
            self.show_code(&rows);
            self.device.device().code_drawn();
            loop {
                match self.device.wait()? {
                    Event::Key(Press::Enter | Press::Cancel) => return Ok(Ok(())),
                    Event::Tick if total == 1 => continue,
                    Event::Tick | Event::Key(Press::Right | Press::Down) => {
                        index = (index + 1) % total;
                    }
                    Event::Key(Press::Left | Press::Up) => index = (index + total - 1) % total,
                    _ => continue,
                }
                break;
            }
        }
    }

    fn show_text(
        &mut self,
        painter: &mut Painter,
        text: &[u8],
    ) -> Result<Result<(), Refusal>, Off> {
        match painter.text(text) {
            Ok(code) => draw(&code, self.frame),
            Err(refusal) => return Ok(Err(refusal)),
        }
        self.show_code(&[b"", b"", b"", b"", b"", b"Enter", b"ends"]);
        while !matches!(self.key()?, Press::Enter | Press::Cancel) {}
        Ok(Ok(()))
    }

    fn saved(&mut self, name: &Name) -> Result<(), Off> {
        let mut rows = [&b""[..]; 6];
        for (row, part) in rows.iter_mut().zip(name.as_bytes().chunks(21)) {
            *row = part;
        }
        self.show(&Screen {
            title: b"Saved",
            rows,
            right: b"Enter: go on",
            ..Screen::default()
        });
        while !matches!(self.key()?, Press::Enter | Press::Cancel) {}
        Ok(())
    }
}

/// How many pixels a square has. With the empty border that a reader needs, both sizes fill the height
/// of the display.
const fn pixels(size: Size) -> usize {
    if size.version == SIZES[0].version {
        3
    } else {
        2
    }
}
const _: () = assert!(SIZES[0].width() * pixels(SIZES[0]) <= HEIGHT);
const _: () = assert!(SIZES[1].width() * pixels(SIZES[1]) <= HEIGHT);

/// Draws a code at the left of the frame, on a white square as high as the frame.
fn draw(code: &Code<'_>, frame: &mut Frame) {
    draw_code(code, frame, HEIGHT, pixels(code.size));
}

/// The top of the text beside a compact receiving code (a 123-pixel square).
pub const ADDRESS_QR_TEXT_AT: (usize, usize) = (132, 24);

fn draw_code(code: &Code<'_>, frame: &mut Frame, width: usize, pixels: usize) {
    let size = code.size;
    frame.fill(0, 0, width, width, Color::White);
    let edge = (width - size.squares() * pixels) / 2;
    for y in 0..size.squares() {
        for x in 0..size.squares() {
            if code.dark(x, y) {
                let (left, top) = (edge + x * pixels, edge + y * pixels);
                frame.fill(left, top, pixels, pixels, Color::Black);
            }
        }
    }
}

/// If a name is too long for a row, two dots take the place of its middle.
fn shorten(name: &Name) -> Line<21> {
    let bytes = name.as_bytes();
    let parts: [&[u8]; 3] = match bytes.len() {
        0..=21 => [bytes, b"", b""],
        length => [&bytes[..9], b"..", &bytes[length - 10..]],
    };
    Line::of(&parts).unwrap_or_default()
}
