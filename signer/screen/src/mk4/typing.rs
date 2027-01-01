//! Predictive words and printable ASCII, entered with the Mk4 number pad.

use super::{keys, Mk4};
use crate::oled::{self, direction};
use crate::{decimal, listed, Line, Off, Panel, Passphrase, Press, Secret, Words, MOST_WORDS};
use oxivault_signer_core::{COLUMNS, ROWS};

const PHONE: &[u8; 26] = b"22233344455566677778889999";
const VISIBLE: usize = ROWS - 1;

fn phone_matches(digits: &[u8]) -> impl Iterator<Item = Line<8>> + '_ {
    (0..2048).map(listed).filter(move |word| {
        let word = word.as_bytes();
        word.len() >= digits.len()
            && word
                .iter()
                .zip(digits)
                .all(|(&letter, &digit)| PHONE[usize::from(letter - b'a')] == digit)
    })
}

impl<D: Panel> Mk4<'_, '_, D> {
    pub(super) fn phone_words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        let mut digits = Secret(Line::<8>::new());
        loop {
            let count = words
                .0
                .as_bytes()
                .iter()
                .filter(|&&byte| byte == b' ')
                .count();
            let ready = matches!(count, 12 | 15 | 18 | 21 | MOST_WORDS);
            let number = decimal(count as u32 + 1);
            let title = Line::<26>::of(&[b"Word ", number.as_bytes()]).unwrap_or_default();
            let title = if count == MOST_WORDS {
                b"24 words"
            } else {
                title.as_bytes()
            };
            let typed = digits.0.as_bytes();

            if typed.is_empty() {
                let last = words
                    .0
                    .as_bytes()
                    .trim_ascii_end()
                    .rsplit(|&byte| byte == b' ')
                    .next()
                    .unwrap_or_default();
                self.page(
                    title,
                    [
                        b"2 ABC  3 DEF  4 GHI",
                        b"5 JKL  6 MNO  7 PQRS",
                        b"8 TUV  9 WXYZ",
                        if ready {
                            b"0 finishes the words"
                        } else {
                            b"1 to leave entry"
                        },
                        if last.is_empty() { b"" } else { b"Last word:" },
                        last,
                    ],
                    None,
                    false,
                    keys!(b"X erase word", b"1 exit"),
                );
            } else {
                self.word_matches(title, typed, None);
            }

            match self.key()? {
                Press::Letter(digit @ b'2'..=b'9') if count < MOST_WORDS => {
                    if digits.0.push(digit) && phone_matches(digits.0.as_bytes()).next().is_none() {
                        digits.0.pop();
                    }
                }
                Press::Enter if !typed.is_empty() => {
                    if let Some(word) = self.pick_word(title, typed)? {
                        for &byte in word.0.as_bytes().iter().chain(b" ") {
                            words.0.push(byte);
                        }
                        digits.0 = Line::new();
                    }
                }
                Press::Letter(b'0') if ready && typed.is_empty() => return Ok(true),
                Press::Cancel if !typed.is_empty() => {
                    digits.0.pop();
                }
                Press::Cancel if count > 0 => {
                    words.0.pop();
                    while words.0.as_bytes().last().is_some_and(|&byte| byte != b' ') {
                        words.0.pop();
                    }
                }
                Press::Cancel => return Ok(false),
                Press::Letter(b'1') if count == 0 && typed.is_empty() => return Ok(false),
                Press::Letter(b'1') if self.edit_cancelled()? => return Ok(false),
                _ => {}
            }
        }
    }

    fn word_matches(&mut self, title: &[u8], typed: &[u8], chosen: Option<usize>) {
        let top = chosen.unwrap_or_default() / VISIBLE * VISIBLE;
        let mut candidates = Secret([Line::<8>::new(); VISIBLE]);
        for (row, word) in candidates.0.iter_mut().zip(phone_matches(typed).skip(top)) {
            *row = word;
        }
        let mut rows = [typed; ROWS];
        for (row, word) in rows[1..].iter_mut().zip(&candidates.0) {
            *row = word.as_bytes();
        }
        let keys = if chosen.is_some() {
            keys!(b"X edit 5/8 move", b"OK take")
        } else {
            keys!(b"X erase 1 exit", b"OK list")
        };
        self.page(
            title,
            rows,
            chosen.map(|index| 1 + index - top),
            false,
            keys,
        );
    }

    fn pick_word(&mut self, title: &[u8], typed: &[u8]) -> Result<Option<Secret<Line<8>>>, Off> {
        let mut chosen = 0;
        let count = phone_matches(typed).count();
        loop {
            self.word_matches(title, typed, Some(chosen));
            match direction(self.key()?) {
                Press::Up => chosen = chosen.saturating_sub(1),
                Press::Down if chosen + 1 < count => chosen += 1,
                Press::Enter => return Ok(phone_matches(typed).nth(chosen).map(Secret)),
                Press::Cancel => return Ok(None),
                _ => {}
            }
        }
    }

    pub(super) fn characters(
        &mut self,
        text: &mut Secret<Passphrase>,
        name: bool,
    ) -> Result<bool, Off> {
        const FIRST: usize = b' ' as usize;
        const COUNT: usize = 95;
        const LIST: usize = 4;
        let limit = if name { 20 } else { COLUMNS * ROWS };
        let title: &[u8] = if name {
            b"Approval name"
        } else {
            b"Passphrase"
        };
        let mut chosen = usize::from(b'A') - FIRST;
        loop {
            let typed = text.0.as_bytes();
            let count = decimal(typed.len() as u32);
            let used = Line::<21>::of(&[count.as_bytes(), b" chars  0 review"]).unwrap_or_default();
            let full = typed.len() == limit;
            let top = chosen / LIST * LIST;
            let letters: [[u8; 1]; LIST] = core::array::from_fn(|i| [(FIRST + top + i) as u8]);
            let mut rows = [&b""[..]; ROWS];
            rows[0] = used.as_bytes();
            rows[1] = &typed[typed.len().saturating_sub(COLUMNS)..];
            for (row, letter) in rows[2..].iter_mut().zip(&letters) {
                *row = match letter[0] {
                    b' ' => b"Space",
                    b'!'..=b'~' => letter,
                    _ => b"",
                };
            }
            let keys = if full {
                keys!(b"5/8 7/9 X erase", b"1 exit")
            } else {
                keys!(b"5/8 7/9 X erase", b"OK add")
            };
            self.page(title, rows, Some(2 + chosen - top), false, keys);
            match direction(self.key()?) {
                Press::Up => chosen = (chosen + COUNT - 1) % COUNT,
                Press::Down => chosen = (chosen + 1) % COUNT,
                Press::Left => chosen = (chosen + COUNT - LIST) % COUNT,
                Press::Right => chosen = (chosen + LIST) % COUNT,
                Press::Letter(b'2') => chosen = usize::from(b'A') - FIRST,
                Press::Letter(b'4') => chosen = usize::from(b'a') - FIRST,
                Press::Letter(b'6') => chosen = usize::from(b'0') - FIRST,
                Press::Enter if !full => {
                    text.0.push((FIRST + chosen) as u8);
                }
                Press::Cancel if !typed.is_empty() => {
                    text.0.pop();
                }
                Press::Cancel => return Ok(false),
                Press::Letter(b'1') if self.edit_cancelled()? => return Ok(false),
                Press::Letter(b'0')
                    if (!name || !typed.is_empty())
                        && self.review_characters(title, typed, count.as_bytes())? =>
                {
                    return Ok(true);
                }
                _ => {}
            }
        }
    }

    fn review_characters(&mut self, title: &[u8], typed: &[u8], count: &[u8]) -> Result<bool, Off> {
        let title = Line::<26>::of(&[title, b": ", count]).unwrap_or_default();
        let mut visible = Secret([0; COLUMNS * ROWS]);
        for (shown, &letter) in visible.0.iter_mut().zip(typed) {
            *shown = if letter == b' ' {
                oled::VISIBLE_SPACE
            } else {
                letter
            };
        }
        let mut rows = [&b""[..]; ROWS];
        for (row, part) in rows
            .iter_mut()
            .zip(visible.0[..typed.len()].chunks(COLUMNS))
        {
            *row = part;
        }
        self.page(
            title.as_bytes(),
            rows,
            None,
            false,
            keys!(b"X edit", b"OK use"),
        );
        loop {
            match self.key()? {
                Press::Enter => return Ok(true),
                Press::Cancel => return Ok(false),
                _ => {}
            }
        }
    }
}
