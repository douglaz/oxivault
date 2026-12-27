//! Typing the seed words. Only letters that lead to a word can be touched, and the words that fit are
//! offered above them.

use crate::face::Touch;
use crate::paint::*;
use crate::Glass;
use oxivault_signer_screen::{
    decimal, listed, Choice, Device, Face, Line, Off, Secret, Words, MOST_WORDS,
};

pub(crate) const ALPHABET: &[u8; 26] = b"abcdefghijklmnopqrstuvwxyz";
const COLUMNS: usize = 6;
const KEY: usize = 72;
const KEYS: usize = 304;
/// How many of the words that fit are offered. A word that is the start of others is the first of them.
const OFFERED: usize = 6;
const OFFERS: usize = 120;

enum Typed {
    Word(Line<8>),
    Cancel,
    List,
    /// The word before goes.
    Delete,
    Done,
}

/// The words of the list that begin with these letters: the first ones, how many there are, and the
/// letters that may come next, with the lowest bit for `a`.
fn fitting(typed: &[u8]) -> ([Line<8>; OFFERED], usize, u32) {
    let (mut first, mut count, mut next) = ([Line::new(); OFFERED], 0, 0);
    for i in 0..2048 {
        let word = listed(i);
        if let Some(rest) = word.as_bytes().strip_prefix(typed) {
            if let Some(place) = first.get_mut(count) {
                *place = word;
            }
            count += 1;
            if let Some(letter) = rest.first() {
                next |= 1 << (letter - b'a');
            }
        }
    }
    (first, count, next)
}

fn each(words: &Words) -> impl Iterator<Item = &[u8]> {
    words
        .as_bytes()
        .split(|b| *b == b' ')
        .filter(|w| !w.is_empty())
}

/// Puts a word into this place, behind which there is a space as behind all words. Without one, the word
/// there goes.
fn replace(words: &mut Secret<Words>, place: usize, new: Option<&Line<8>>) {
    let mut changed = Secret(Words::new());
    let mut add = |word: &[u8]| {
        for &byte in word.iter().chain(b" ") {
            changed.0.push(byte);
        }
    };
    for (i, word) in each(&words.0).enumerate() {
        if i != place {
            add(word);
        } else if let Some(new) = new {
            add(new.as_bytes());
        }
    }
    if let (Some(new), true) = (new, place == each(&words.0).count()) {
        add(new.as_bytes());
    }
    words.0 = changed.0;
}

impl<G: Glass + Device> Touch<'_, G> {
    pub(crate) fn words(&mut self, words: &mut Secret<Words>) -> Result<bool, Off> {
        // The place of a word that is typed again.
        let mut again = None;
        loop {
            let count = each(&words.0).count();
            match self.word(words, again)? {
                Typed::Word(word) => {
                    let word = Secret(word);
                    replace(words, again.unwrap_or(count), Some(&word.0));
                    if again.is_some() {
                        again = self.list(words)?;
                    }
                }
                Typed::List => again = self.list(words)?,
                Typed::Delete => replace(words, count - 1, None),
                Typed::Done => return Ok(true),
                Typed::Cancel if again.is_some() => again = self.list(words)?,
                Typed::Cancel if count == 0 => return Ok(false),
                Typed::Cancel => {
                    let rows: [&[u8]; 2] = [b"Go on typing", b"Forget them"];
                    if let Choice::Row(1) = self.choose(b"Forget these words?", &rows)? {
                        return Ok(false);
                    }
                }
            }
        }
    }

    /// One word, behind the others or in the place of one of them.
    fn word(&mut self, words: &Secret<Words>, again: Option<usize>) -> Result<Typed, Off> {
        let count = each(&words.0).count();
        let full = again.is_none() && count == MOST_WORDS;
        let number = decimal(again.unwrap_or(count) as u32 + 1);
        let title = Line::<26>::of(&[b"Word ", number.as_bytes()]).unwrap_or_default();
        self.page(if full { b"24 words" } else { title.as_bytes() }, false);
        let mut typed = Secret(Line::<8>::new());
        loop {
            let letters = typed.0.as_bytes();
            let (offers, fit, next) = fitting(letters);
            let mut buttons = Buttons::new();
            for (i, letter) in ALPHABET.chunks(1).enumerate() {
                let y = KEYS + i / COLUMNS * (KEY + GAP);
                let area = Area::beside(i % COLUMNS, COLUMNS, y, KEY);
                let on = !full && next >> i & 1 == 1;
                buttons.add(area, letter, if on { Look::Plain } else { Look::Off });
            }
            let last = |i| Area::beside(i, 3, LAST, HIGH);
            let cancel = buttons.add(last(0), b"Cancel", Look::Plain);
            let look = |on| if on { Look::Plain } else { Look::Off };
            let list = buttons.add(last(1), b"Words", look(count > 0 && again.is_none()));
            let some = !letters.is_empty() || count > 0 && again.is_none();
            let delete = buttons.add(last(2), b"Delete", look(some));
            let offered = delete + 1;

            self.glass
                .fill(Area::new(0, 56, WIDTH, KEYS - GAP - 56), BLACK);
            if letters.is_empty() {
                let before = match again {
                    Some(place) => Some(place),
                    None => count.checked_sub(1),
                };
                match before {
                    None => {
                        SMALL.write(self.glass, EDGE, 72, b"Type the first word", WHITE);
                        SMALL.write(self.glass, EDGE, 112, b"of your test wallet.", WHITE);
                    }
                    Some(place) => {
                        let text: &[u8] = if again.is_some() {
                            b"Type it again. Now it is:"
                        } else {
                            b"The word before was:"
                        };
                        let word = each(&words.0).nth(place).unwrap_or(b"");
                        SMALL.write(self.glass, EDGE, 72, text, SILVER);
                        BIG.write(self.glass, EDGE, 112, word, WHITE);
                    }
                }
                if again.is_none() && matches!(count, 12 | 15 | 18 | 21 | 24) {
                    let area = Area::beside(0, 1, OFFERS + HIGH + GAP, HIGH);
                    buttons.add(area, b"That was the last", Look::Main);
                }
            } else {
                BIG.write(self.glass, EDGE, 64, letters, WHITE);
                let end = EDGE + letters.len() * BIG.step;
                self.glass.fill(Area::new(end + 4, 106, 20, 4), WHITE);
                for (i, word) in offers.iter().take(fit).enumerate() {
                    let area = Area::beside(i % 3, 3, OFFERS + i / 3 * (HIGH + GAP), HIGH);
                    buttons.add(area, word.as_bytes(), Look::Main);
                }
            }
            buttons.draw(self.glass);
            match self.pick(&buttons)? {
                i if i == cancel => return Ok(Typed::Cancel),
                i if i == list => return Ok(Typed::List),
                i if i == delete => {
                    if typed.0.pop().is_none() {
                        return Ok(Typed::Delete);
                    }
                }
                i if i == offered && letters.is_empty() => return Ok(Typed::Done),
                i if i >= offered => return Ok(Typed::Word(offers[i - offered])),
                i => {
                    typed.0.push(ALPHABET[i]);
                }
            }
        }
    }

    /// All words so far, twelve on a page. One that is touched is typed again.
    fn list(&mut self, words: &Secret<Words>) -> Result<Option<usize>, Off> {
        const SHOWN: usize = 12;
        const PITCH: usize = 100;
        let count = each(&words.0).count();
        let mut top = 0;
        loop {
            self.page(b"Touch a word to correct it", false);
            let mut buttons = Buttons::new();
            let shown = SHOWN.min(count - top);
            for i in 0..shown {
                // The first six are at the left.
                let area = Area::beside(i / 6, 2, TOP + i % 6 * PITCH, HIGH);
                buttons.add(area, b"", Look::Plain);
            }
            let more = buttons.add(
                Area::beside(0, 2, LAST, HIGH),
                b"Others",
                if count > SHOWN {
                    Look::Plain
                } else {
                    Look::Off
                },
            );
            buttons.add(Area::beside(1, 2, LAST, HIGH), b"Go on", Look::Main);
            buttons.draw(self.glass);
            for (i, word) in each(&words.0).skip(top).take(SHOWN).enumerate() {
                let Area { x, y, .. } = buttons.all()[i].area;
                let number = decimal((top + i + 1) as u32);
                SMALL.write(self.glass, x + 4, y + 26, number.as_bytes(), SILVER);
                BIG.write(self.glass, x + 44, y + 18, word, WHITE);
            }
            match self.pick(&buttons)? {
                i if i < shown => return Ok(Some(top + i)),
                i if i == more => top = if top == 0 { SHOWN } else { 0 },
                _ => return Ok(None),
            }
        }
    }
}

const TOP: usize = 72;
