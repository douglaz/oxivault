//! Typing the seed words, with the word list of BIP-39 at hand.

use crate::ui::{Screen, Ui};
use crate::Panel;
use crate::{Line, Off, Press, Secret};
use oxivault_signer_core::{COLUMNS, WORDS};

/// 24 words of 8 letters, with a space behind each one.
pub type Words = Line<216>;
/// All of it can be seen at once.
pub type Passphrase = Line<126>;

pub const MOST_WORDS: usize = 24;
/// The rows below the one with the letters.
const LISTED: usize = 5;

/// The letters of the word at position `i` of the list.
pub fn listed(i: usize) -> Line<8> {
    let mut word = Line::new();
    for byte in WORDS[i / 32][i % 32].to_be_bytes() {
        if byte != 0 {
            word.push(byte);
        }
    }
    word
}

/// The words of the list that begin with these letters are neighbours: the first one, and how many.
pub fn matches(letters: &[u8]) -> (usize, usize) {
    let fits = |i: &usize| listed(*i).as_bytes().starts_with(letters);
    let first = (0..2048).find(fits).unwrap_or(0);
    (first, (0..2048).filter(fits).count())
}

/// Lets the user type words behind those that are there, with a space behind each one. Says whether
/// the user has finished, or wants to leave.
pub fn enter_words<D: Panel>(ui: &mut Ui<'_, D>, words: &mut Secret<Words>) -> Result<bool, Off> {
    let mut letters = Secret(Line::<8>::new());
    let mut chosen = 0;
    loop {
        let count = words.0.as_bytes().iter().filter(|b| **b == b' ').count();
        let typed = letters.0.as_bytes();
        let (first, found) = matches(typed);
        if typed.is_empty() {
            show_so_far(ui, words, count);
        } else {
            show_matches(ui, count, typed, first, found, chosen);
        }
        match ui.key()? {
            Press::Letter(letter) if count < MOST_WORDS => {
                let letter = letter.to_ascii_lowercase();
                // A letter that leads to no word is not taken.
                if letters.0.push(letter) {
                    if matches(letters.0.as_bytes()).1 == 0 {
                        letters.0.pop();
                    } else {
                        chosen = 0;
                    }
                }
            }
            Press::Enter if letters.0.as_bytes().is_empty() => return Ok(true),
            Press::Enter => {
                let word = Secret(listed(first + chosen));
                for &byte in word.0.as_bytes().iter().chain(b" ") {
                    words.0.push(byte);
                }
                letters.0 = Line::new();
                chosen = 0;
            }
            Press::Delete => {
                chosen = 0;
                if letters.0.pop().is_none() {
                    // The last word goes, with its space.
                    words.0.pop();
                    while words.0.as_bytes().last().is_some_and(|b| *b != b' ') {
                        words.0.pop();
                    }
                }
            }
            Press::Up => chosen = chosen.saturating_sub(1),
            Press::Down if !letters.0.as_bytes().is_empty() && chosen + 1 < found => chosen += 1,
            Press::Cancel => return Ok(false),
            _ => {}
        }
    }
}

fn title(count: usize) -> Line<26> {
    let number = crate::line::decimal(count as u32 + 1);
    Line::of(&[b"Word ", number.as_bytes()]).unwrap_or_default()
}

fn show_so_far<D: Panel>(ui: &mut Ui<'_, D>, words: &Secret<Words>, count: usize) {
    let text = words.0.as_bytes().trim_ascii_end();
    let last = text.rsplit(|b| *b == b' ').next().unwrap_or(b"");
    let may_be_all = matches!(count, 12 | 15 | 18 | 21 | 24);
    let mut rows: [&[u8]; 6] = [
        b"Type the first word",
        b"of your test wallet.",
        b"",
        b"",
        b"",
        b"",
    ];
    if count > 0 {
        rows = [
            b"The last word was",
            last,
            b"",
            b"Type the next one.",
            b"",
            b"",
        ];
    }
    if may_be_all {
        rows[4] = b"Or Enter, if this was";
        rows[5] = b"the last one.";
    }
    if count == MOST_WORDS {
        rows[3] = b"";
        rows[4] = b"These are all words.";
        rows[5] = b"";
    }
    let number = title(count);
    ui.show(&Screen {
        title: if count == MOST_WORDS {
            b"24 words"
        } else {
            number.as_bytes()
        },
        rows,
        left: if count > 0 { b"Delete" } else { b"" },
        right: if may_be_all { b"Enter: go on" } else { b"" },
        ..Screen::default()
    });
}

fn show_matches<D: Panel>(
    ui: &mut Ui<'_, D>,
    count: usize,
    typed: &[u8],
    first: usize,
    found: usize,
    chosen: usize,
) {
    let top = chosen - chosen % LISTED;
    let words: [Line<8>; LISTED] = core::array::from_fn(|i| {
        if top + i < found {
            listed(first + top + i)
        } else {
            Line::new()
        }
    });
    let mut rows = [typed; 6];
    for (row, word) in rows[1..].iter_mut().zip(&words) {
        *row = word.as_bytes();
    }
    ui.show(&Screen {
        title: title(count).as_bytes(),
        rows,
        chosen: Some(1 + chosen - top),
        left: if found > 1 { b"Up, Down" } else { b"" },
        right: b"Enter: take it",
        ..Screen::default()
    });
}

/// The passphrase, which may be empty. It is shown, because a mistake would open another wallet. Says
/// whether the user has finished, or wants to leave.
pub fn enter_passphrase<D: Panel>(
    ui: &mut Ui<'_, D>,
    passphrase: &mut Secret<Passphrase>,
    approval_name: bool,
) -> Result<bool, Off> {
    loop {
        let typed = passphrase.0.as_bytes();
        let mut rows: [&[u8]; 6] = [
            b"Type the passphrase.",
            b"",
            b"Or only Enter, if",
            b"there is none.",
            b"",
            b"",
        ];
        if approval_name {
            rows = [b"Type a name.", b"1 to 20 characters.", b"", b"", b"", b""];
        }
        if !typed.is_empty() {
            rows = [b""; 6];
            for (row, part) in rows.iter_mut().zip(typed.chunks(COLUMNS)) {
                *row = part;
            }
        }
        let count = crate::line::decimal(typed.len() as u32);
        let characters: &[u8] = match typed.len() {
            1 => b" character",
            // Three digits need the room between this and the name of the key.
            100.. => b" chars",
            _ => b" characters",
        };
        ui.show(&Screen {
            title: if approval_name {
                b"Approval name"
            } else if passphrase.0.is_full() {
                b"Passphrase full"
            } else {
                b"Passphrase"
            },
            rows,
            // Spaces at the end can only be counted.
            left: Line::<26>::of(&[count.as_bytes(), characters])
                .unwrap_or_default()
                .as_bytes(),
            right: b"Enter: go on",
            ..Screen::default()
        });
        match ui.key()? {
            Press::Letter(letter) if !approval_name || typed.len() < 20 => {
                passphrase.0.push(letter);
            }
            Press::Delete => {
                passphrase.0.pop();
            }
            Press::Enter if !approval_name || !typed.is_empty() => return Ok(true),
            Press::Cancel => return Ok(false),
            _ => {}
        }
    }
}
