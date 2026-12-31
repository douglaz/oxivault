//! Words, passphrases and names, chosen letter by letter.

use crate::page::Page;
use crate::{Cube, CHOOSE, MOVE};
use oxivault_signer_core::{COLUMNS, ROWS, TITLE_COLUMNS};
use oxivault_signer_screen::{
    decimal, listed, matches, Line, Off, Panel, Passphrase, Press, Secret, Words, MOST_WORDS,
};

/// So many words fit on a page, in two columns.
const LISTED: usize = 10;

const SMALL: &[u8] = b"abcdefghijklmnopqrstuvwxyz";
const CAPITAL: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ";
const DIGITS: &[u8] = b"0123456789";
const SIGNS: &[u8] = b".,:;!?'\"-+*/=()@#$&%<>[]{}\\|^~`_";

impl<D: Panel> Cube<'_, D> {
    /// Lets the user choose words behind those that are there, with a space behind each one. Says whether
    /// the user has finished, or wants to leave.
    pub(super) fn words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        let mut typed = Secret(Line::<8>::new());
        loop {
            let (first, found) = matches(typed.0.as_bytes());
            if typed.0.as_bytes().is_empty() {
                match self.first_letter(words)? {
                    First::Letter(letter) => {
                        typed.0.push(letter);
                    }
                    First::Done => return Ok(true),
                    First::Delete => {
                        words.0.pop();
                        while words.0.as_bytes().last().is_some_and(|&byte| byte != b' ') {
                            words.0.pop();
                        }
                    }
                    First::Leave if words.0.as_bytes().is_empty() || self.discard()? => {
                        return Ok(false);
                    }
                    First::Leave => {}
                }
            } else if found > LISTED {
                match self.next_letter(&typed, words, first, found)? {
                    Some(letter) => typed.0.push(letter),
                    None => typed.0.pop().is_some(),
                };
            } else if let Some(word) = self.whole_word(&typed, words, first, found)? {
                for &byte in word.0.as_bytes().iter().chain(b" ") {
                    words.0.push(byte);
                }
                typed.0 = Line::new();
            } else {
                typed.0.pop();
            }
        }
    }

    /// Between two words. If these may be all of them, the mark is on the row that says so.
    fn first_letter(&mut self, words: &Secret<Words>) -> Result<First, Off> {
        let count = count(words);
        let ready = matches!(count, 12 | 15 | 18 | 21 | MOST_WORDS);
        let last = words.0.as_bytes().trim_ascii_end();
        let last = last.rsplit(|&byte| byte == b' ').next().unwrap_or_default();
        let row = Secret(if count == 0 {
            Line::<COLUMNS>::of(&[b"Choose its letters."]).unwrap_or_default()
        } else {
            Line::of(&[b"Last word: ", last]).unwrap_or_default()
        });
        let title = title(words);
        let mut page = Page::new(
            title.as_bytes(),
            [row.0.as_bytes(), b"", b"", b"", b"", b""],
            MOVE,
            CHOOSE,
        );
        let letters = next_letters(b"", 0, 2048);
        let letters = if count < MOST_WORDS {
            letters.as_bytes()
        } else {
            b""
        };
        if ready {
            page.cells.row(1, b"These are all words");
        }
        page.cells.letters(2, letters);
        if count > 0 {
            page.cells.words(5, &[b"Delete word"]);
        }
        page.cells.words(5, &[b"Leave"]);
        let picked = self.pick(&page, 0, true)?;
        let Some(picked) = picked.checked_sub(usize::from(ready)) else {
            return Ok(First::Done);
        };
        Ok(match picked.checked_sub(letters.len()) {
            None => First::Letter(letters[picked]),
            Some(0) if count > 0 => First::Delete,
            Some(_) => First::Leave,
        })
    }

    /// Only letters that lead to a word. Nothing, if the one before goes.
    fn next_letter(
        &mut self,
        typed: &Secret<Line<8>>,
        words: &Secret<Words>,
        first: usize,
        found: usize,
    ) -> Result<Option<u8>, Off> {
        let title = title(words);
        let typed = typed.0.as_bytes();
        let mut page = Page::new(
            title.as_bytes(),
            [typed, b"", b"", b"", b"", b""],
            MOVE,
            CHOOSE,
        );
        let letters = next_letters(typed, first, found);
        page.cells.letters(2, letters.as_bytes());
        page.cells.words(5, &[b"Delete letter"]);
        let picked = self.pick(&page, 0, true)?;
        Ok(letters.as_bytes().get(picked).copied())
    }

    /// One of the few words that still fit. Nothing, if the last letter goes.
    fn whole_word(
        &mut self,
        typed: &Secret<Line<8>>,
        words: &Secret<Words>,
        first: usize,
        found: usize,
    ) -> Result<Option<Secret<Line<8>>>, Off> {
        let title = title(words);
        let fitting: Secret<[Line<8>; LISTED]> = Secret(core::array::from_fn(|i| {
            if i < found {
                listed(first + i)
            } else {
                Line::new()
            }
        }));
        let mut page = Page::new(
            title.as_bytes(),
            [typed.0.as_bytes(), b"", b"", b"", b"", b""],
            MOVE,
            b"Enter: take it",
        );
        for (i, word) in fitting.0[..found].iter().enumerate() {
            page.cells.at(1 + i / 2, i % 2 * 11, 8, word.as_bytes());
        }
        page.cells.at(0, 11, 6, b"Delete");
        let picked = self.pick(&page, 0, true)?;
        Ok(fitting.0[..found].get(picked).copied().map(Secret))
    }

    /// Says whether the user has finished, or wants to leave.
    pub(super) fn characters(
        &mut self,
        text: &mut Secret<Passphrase>,
        name: bool,
    ) -> Result<bool, Off> {
        const DELETE: usize = 3;
        const LEAVE: usize = 4;
        let mut marked = 0;
        loop {
            let typed = text.0.as_bytes();
            let title = text_title(typed, name);
            let mut page = Page::new(
                title.as_bytes(),
                [end(typed), b"", b"", b"", b"", b""],
                MOVE,
                CHOOSE,
            );
            page.cells.row(1, b"Small letters");
            page.cells.row(2, b"Capital letters");
            page.cells.row(3, b"Digits and signs");
            page.cells.words(4, &[b"Delete one", b"Leave"]);
            page.cells.row(5, b"Go on");
            marked = self.pick(&page, marked, true)?;
            match marked {
                0 => self.group(text, name, SMALL)?,
                1 => self.group(text, name, CAPITAL)?,
                2 => self.group(text, name, DIGITS)?,
                DELETE => {
                    text.0.pop();
                }
                LEAVE if typed.is_empty() || self.discard()? => return Ok(false),
                LEAVE => {}
                _ if name && typed.is_empty() => {}
                _ if self.whole_text(typed, name)? => return Ok(true),
                _ => {}
            }
        }
    }

    /// Adds letters of one group until the user has enough of them.
    fn group(
        &mut self,
        text: &mut Secret<Passphrase>,
        name: bool,
        group: &[u8],
    ) -> Result<(), Off> {
        let mut marked = 0;
        loop {
            let typed = text.0.as_bytes();
            let title = text_title(typed, name);
            let mut page = Page::new(
                title.as_bytes(),
                [end(typed), b"", b"", b"", b"", b""],
                MOVE,
                CHOOSE,
            );
            page.cells.letters(1, group);
            let digits = group == DIGITS;
            if digits {
                page.cells.letters(2, SIGNS);
                page.cells.words(5, &[b"Space"]);
            }
            page.cells.words(5, &[b"Other letters"]);
            marked = self.pick(&page, marked, true)?;
            let signs = group.iter().chain(if digits { SIGNS } else { b"" });
            let signs = signs.chain(if digits { b" " } else { &b""[..] });
            match signs.copied().nth(marked) {
                Some(letter) if typed.len() < limit(name) => {
                    text.0.push(letter);
                }
                Some(_) => {}
                None => return Ok(()),
            }
        }
    }

    /// All of it on one page. Previous goes back to the letters.
    fn whole_text(&mut self, typed: &[u8], name: bool) -> Result<bool, Off> {
        let title = text_title(typed, name);
        let mut rows = [&b""[..]; ROWS];
        for (row, part) in rows.iter_mut().zip(typed.chunks(COLUMNS)) {
            *row = part;
        }
        if typed.is_empty() {
            rows[0] = b"There is none.";
        }
        self.show(&Page::new(
            title.as_bytes(),
            rows,
            b"Previous: change it",
            b"Enter: use it",
        ));
        loop {
            match self.key()? {
                Press::Enter => return Ok(true),
                Press::Up => return Ok(false),
                _ => {}
            }
        }
    }
}

enum First {
    Letter(u8),
    Delete,
    Leave,
    Done,
}

fn count(words: &Secret<Words>) -> usize {
    words.0.as_bytes().iter().filter(|&&b| b == b' ').count()
}

fn title(words: &Secret<Words>) -> Line<TITLE_COLUMNS> {
    match count(words) {
        MOST_WORDS => Line::of(&[b"24 words"]),
        count => Line::of(&[b"Word ", decimal(count as u32 + 1).as_bytes()]),
    }
    .unwrap_or_default()
}

/// The letters that may follow, in the words of this part of the list.
fn next_letters(typed: &[u8], first: usize, found: usize) -> Line<26> {
    let mut letters = Line::new();
    for i in first..first + found {
        if let Some(&letter) = listed(i).as_bytes().get(typed.len()) {
            if letters.as_bytes().last() != Some(&letter) {
                letters.push(letter);
            }
        }
    }
    letters
}

fn limit(name: bool) -> usize {
    if name {
        20
    } else {
        COLUMNS * ROWS
    }
}

/// Spaces at the end can only be counted, so the title has the number.
fn text_title(typed: &[u8], name: bool) -> Line<TITLE_COLUMNS> {
    let what: &[u8] = if name {
        b"Approval name: "
    } else {
        b"Passphrase: "
    };
    let full: &[u8] = if typed.len() == limit(name) {
        b" full"
    } else {
        b""
    };
    Line::of(&[what, decimal(typed.len() as u32).as_bytes(), full]).unwrap_or_default()
}

fn end(typed: &[u8]) -> &[u8] {
    &typed[typed.len().saturating_sub(COLUMNS)..]
}
