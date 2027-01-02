//! The signer on the Mk4's OLED and 12 keys.

mod typing;

use crate::app::run;
use crate::codes::{CodePart, Painter, Size};
use crate::oled::{self, direction};
use crate::quiet::Quiet;
use crate::{
    decimal, dice_counts, wrap, AddressKey, AddressPage, Choice, Color, Device, End, Face, File,
    Files, Frame, Heard, Line, Memory, Name, NumberFor, Off, Panel, Passphrase, Press, Progress,
    ReviewAction, Screen, Secret, Then, Throws, Ui, Words, LAST_INDEX,
};
use oxivault_signer_core::{Curve, Key, Refusal, Splitter, ROWS};

macro_rules! keys {
    ($left:literal, $right:literal) => {
        const { oled::keys($left, $right) }
    };
}
use keys;

struct Mk4<'a, 'b, D>(Ui<'a, Quiet<'b, D>>);

/// Runs the same wallet on the device or in its desktop simulator.
pub fn run_mk4<C: Curve, D: Panel + Device>(
    curve: &C,
    device: &mut D,
    frame: &mut Frame,
    memory: Memory<'_>,
) -> End {
    let mut quiet = Quiet::new(device);
    run(
        curve,
        &mut Mk4(Ui {
            device: &mut quiet,
            frame,
        }),
        memory,
    )
}

/// The page number and the keys beside `right`. A payment can have more than a thousand pages. Then there
/// is no room to name the key that goes back.
fn review_keys(number: usize, count: usize, right: &[u8]) -> Line<{ oled::LEGEND_COLUMNS }> {
    let (this, all) = (decimal(number as u32), decimal(count as u32));
    let mut line =
        Line::of(&[this.as_bytes(), b"/", all.as_bytes(), b" X exit"]).unwrap_or_default();
    if number > 1 && line.as_bytes().len() + 3 + right.len() <= oled::LEGEND_COLUMNS {
        for &letter in b" 7<" {
            line.push(letter);
        }
    }
    line
}

impl<D: Panel> Mk4<'_, '_, D> {
    fn page(
        &mut self,
        title: &[u8],
        rows: [&[u8]; ROWS],
        chosen: Option<usize>,
        warns: bool,
        [left, right]: [&[u8]; 2],
    ) {
        self.0.show(&Screen {
            title,
            rows,
            chosen,
            warns,
            left,
            right,
        });
    }

    fn key(&mut self) -> Result<Press, Off> {
        self.0.key()
    }

    fn edit_cancelled(&mut self) -> Result<bool, Off> {
        Ok(matches!(
            self.0
                .choose(b"Discard this entry?", &[b"Keep typing", b"Discard"])?,
            Choice::Row(1)
        ))
    }
}

impl<D: Panel + Device> Face for Mk4<'_, '_, D> {
    type Device = D;
    const UPDATES: bool = true;
    const QR_FILES: bool = false;
    const NO_CARD: &'static str = "Put a microSD card in the slot.";
    const LOCKED: &'static str =
        "No key was pressed for five minutes. The words have been forgotten.";

    fn device(&mut self) -> &mut D {
        self.0.device.device()
    }

    fn wipe(&mut self) {
        *self.0.frame = Frame::new();
        self.0.device.show(self.0.frame);
    }

    fn was_quiet(&mut self) -> bool {
        self.0.device.was_quiet()
    }

    fn switch_off(&mut self) -> Result<bool, Off> {
        self.page(
            b"Switching off",
            wrap("The signer will forget the words and go dark. Unplug USB to cut power."),
            None,
            false,
            keys!(b"X back", b"OK blank"),
        );
        loop {
            match self.key()? {
                Press::Enter => return Ok(true),
                Press::Cancel => return Ok(false),
                _ => {}
            }
        }
    }

    fn tell(&mut self, title: &[u8], warns: bool, text: &str) -> Result<(), Off> {
        self.page(
            title,
            wrap(text),
            None,
            warns,
            keys!(b"X back", b"OK go on"),
        );
        while !matches!(self.key()?, Press::Enter | Press::Cancel) {}
        Ok(())
    }

    fn wait_for(&mut self, text: &str) {
        self.0.wait_for(text);
    }

    fn choose(&mut self, title: &[u8], rows: &[&[u8]]) -> Result<Choice, Off> {
        self.0.choose(title, rows)
    }

    fn choose_file(&mut self, files: &Files) -> Result<Option<File>, Off> {
        self.0.choose_file(files)
    }

    fn enter_words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        let result = self.phone_words(words);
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
        loop {
            let rolls = throws.0.as_bytes();
            let [count, needed] = dice_counts(rolls.len(), minimum);
            let ready = rolls.len() >= minimum;
            self.page(
                b"Throw the dice",
                [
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
                None,
                false,
                if ready {
                    keys!(b"X undo 0 exit", b"OK make")
                } else {
                    keys!(b"X undo", b"0 exit")
                },
            );
            match self.key()? {
                Press::Letter(digit @ b'1'..=b'6') => {
                    throws.0.push(digit);
                }
                Press::Cancel => {
                    throws.0.pop();
                }
                Press::Letter(b'0') if rolls.is_empty() => return Ok(false),
                Press::Letter(b'0') => {
                    if self.edit_cancelled()? {
                        *throws = Secret(Throws::new());
                        return Ok(false);
                    }
                }
                Press::Enter if ready => return Ok(true),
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
        let keys = match (back, then) {
            (_, Then::Words) => keys!(b"X exit", b"OK show"),
            (_, Then::Typing) => keys!(b"X exit 7 back", b"OK type"),
            (_, Then::Wallet) => keys!(b"X exit 7 back", b"OK go on"),
            (true, Then::More) => keys!(b"X exit 7 back", b"OK next"),
            (false, Then::More) => keys!(b"X exit", b"OK next"),
        };
        let last = matches!(then, Then::Typing | Then::Wallet);
        self.page(title, *rows, None, then == Then::Words, keys);
        loop {
            match direction(self.key()?) {
                Press::Cancel => {
                    self.blank();
                    return Ok(Key::Cancel);
                }
                Press::Left | Press::Up if back => return Ok(Key::Back),
                Press::Enter | Press::Right | Press::Down if !last => return Ok(Key::Next),
                Press::Enter => {
                    self.blank();
                    return Ok(Key::Next);
                }
                _ => {}
            }
        }
    }

    fn code_part(&mut self, part: &CodePart<'_>) -> Result<Key, Off> {
        let frame = &mut *self.0.frame;
        frame.fill(0, 0, oled::WIDTH, oled::HEIGHT, Color::Black);
        part.paint(12, |x, y, width, height, dark| {
            let color = if dark { Color::Black } else { Color::White };
            frame.fill(1 + x, 1 + y, width, height, color);
        });
        let [place, number] = part.place();
        let rows: [&[u8]; 7] = [
            b"Hide this!",
            place.as_bytes(),
            number.as_bytes(),
            b"",
            if part.is_last() {
                b"OK done"
            } else {
                b"OK next"
            },
            if part.is_first() { b"" } else { b"7 back" },
            b"X leave",
        ];
        for (i, row) in rows.iter().enumerate() {
            frame.write(68, 4 + i * 8, &crate::OLED_BODY, row, Color::White);
        }
        self.0.device.show(self.0.frame);
        loop {
            return Ok(match direction(self.key()?) {
                Press::Cancel => Key::Cancel,
                Press::Left | Press::Up if !part.is_first() => Key::Back,
                Press::Right | Press::Down if !part.is_last() => Key::Next,
                Press::Enter => Key::Next,
                _ => continue,
            });
        }
    }

    fn enter_number(&mut self, field: NumberFor) -> Result<Option<u32>, Off> {
        let mut number = 0u64;
        loop {
            let digits = decimal(number as u32);
            let valid = number <= LAST_INDEX as u64;
            let advice: [&[u8]; 3] = match field {
                NumberFor::WatchAccount => [
                    b"This key shows all",
                    b"payments. It cannot",
                    b"spend any coins.",
                ],
                _ => [b"", b"", b""],
            };
            self.page(
                field.title(),
                [
                    field.label(),
                    if valid {
                        digits.as_bytes()
                    } else {
                        b"Number is too large"
                    },
                    b"X on zero goes back",
                    advice[0],
                    advice[1],
                    advice[2],
                ],
                None,
                !valid,
                if valid {
                    keys!(b"X erase", b"OK go on")
                } else {
                    keys!(b"X erase", b"")
                },
            );
            match self.key()? {
                Press::Letter(digit @ b'0'..=b'9') if valid => {
                    number = number * 10 + u64::from(digit - b'0');
                }
                Press::Cancel if number != 0 => number /= 10,
                Press::Cancel => return Ok(None),
                Press::Enter if valid => return Ok(Some(number as u32)),
                _ => {}
            }
        }
    }

    fn receiving(&mut self, page: &AddressPage) -> Result<AddressKey, Off> {
        self.page(
            page.title().as_bytes(),
            page.rows().each_ref().map(|row| row.as_bytes()),
            None,
            false,
            keys!(b"7/9 move 0 index", b"OK QR"),
        );
        loop {
            return Ok(match direction(self.key()?) {
                Press::Left | Press::Up if page.path.index > 0 => AddressKey::Previous,
                Press::Right | Press::Down if page.path.index < LAST_INDEX => AddressKey::Next,
                Press::Letter(b'0') => AddressKey::Index,
                Press::Enter => AddressKey::Code,
                Press::Cancel => AddressKey::Close,
                _ => continue,
            });
        }
    }

    fn receiving_code(
        &mut self,
        painter: &mut Painter,
        page: &AddressPage,
    ) -> Result<Result<(), Refusal>, Off> {
        let code = match painter.oled_address(page.address.as_bytes()) {
            Ok(code) => code,
            Err(refusal) => return Ok(Err(refusal)),
        };
        // Two dots for each square. The empty border is whole at the sides, and above and below it takes
        // what the display has left: 3.5 squares for a short address, 1.5 for a long one.
        let frame = &mut *self.0.frame;
        let squares = code.size.squares();
        let (left, top) = (8, (oled::HEIGHT - 2 * squares) / 2);
        frame.fill(0, 0, oled::WIDTH, oled::HEIGHT, Color::Black);
        frame.fill(0, 0, 2 * squares + 2 * left, oled::HEIGHT, Color::White);
        for y in 0..squares {
            for x in 0..squares {
                if code.dark(x, y) {
                    frame.fill(left + 2 * x, top + 2 * y, 2, 2, Color::Black);
                }
            }
        }
        frame.write(84, 24, &crate::OLED_BODY, b"X back", Color::White);
        self.0.device.show(self.0.frame);
        while !matches!(self.key()?, Press::Enter | Press::Cancel) {}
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
        let right: &[u8] = match (last, action) {
            (true, ReviewAction::Sign) => b"3 sign",
            (true, ReviewAction::ApproveList) => b"3 approve",
            (true, ReviewAction::OpenWallet) => b"3 open",
            (false, _) => b"OK next",
        };
        let left = review_keys(number, count, right);
        self.page(
            title,
            *rows,
            None,
            title.starts_with(b"Warning"),
            [left.as_bytes(), right],
        );
        loop {
            return Ok(match direction(self.key()?) {
                Press::Cancel => Key::Cancel,
                Press::Left | Press::Up if number > 1 => Key::Back,
                Press::Enter | Press::Right | Press::Down if !last => Key::Next,
                Press::Letter(b'3') if last => Key::Approve,
                _ => continue,
            });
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
        self.0.saved(name)
    }
}

#[test]
fn keys_fit_beside_the_longest_page_number() {
    for (count, right) in [
        (9999, &b"OK next"[..]),
        (9999, b"3 sign"),
        (999, b"3 approve"),
    ] {
        for number in [1, 2, 99, 100, 999, 1000, count]
            .into_iter()
            .filter(|&n| n <= count)
        {
            let left = review_keys(number, count, right);
            assert!(left.as_bytes().ends_with(b"X exit") || left.as_bytes().ends_with(b" 7<"));
            assert!(left.as_bytes().len() + right.len() <= oled::LEGEND_COLUMNS);
        }
    }
    assert_eq!(review_keys(2, 4, b"OK next").as_bytes(), b"2/4 X exit 7<");
}
