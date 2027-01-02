//! Collecting throws, displaying the new words, and checking that the user can read their copy.

use crate::{decimal, Choice, Face, Line, Off, Secret, Then, Words};
use oxivault_signer_core::{words_from_dice, DiceLength, DiceRefusal, Key, MAX_THROWS, ROWS};

pub type Throws = Line<MAX_THROWS>;

const PRIVATE: &[u8] = b"Keep these private";

pub fn dice_counts(count: usize, minimum: usize) -> [Line<21>; 2] {
    let count = decimal(count as u32);
    let minimum = decimal(minimum as u32);
    [
        Line::of(&[b"Throws: ", count.as_bytes()]).unwrap_or_default(),
        Line::of(&[b"Need at least ", minimum.as_bytes()]).unwrap_or_default(),
    ]
}

pub fn dice_refusal(reason: DiceRefusal) -> &'static str {
    match reason {
        DiceRefusal::TooFew => "There are too few throws.",
        DiceRefusal::TooMany => "There can be at most 256 throws.",
        DiceRefusal::InvalidThrow => "Use only the digits 1 through 6.",
        DiceRefusal::BadDice => {
            "One face came too often, or the throws repeat. Start with fresh throws."
        }
    }
}

/// The letters are packed into the low bytes of each entry. The screen's usual word buffer has a
/// space after every word.
pub fn copy_packed(packed: &[u64; 24], out: &mut Words) {
    *out = Words::new();
    for word in packed.iter().take_while(|word| **word != 0) {
        for byte in word.to_be_bytes() {
            if byte != 0 {
                out.push(byte);
            }
        }
        out.push(b' ');
    }
}

/// The other way round. Gives the number of words.
pub(crate) fn pack(words: &Words, packed: &mut [u64; 24]) -> usize {
    let mut count = 0;
    let letters = words.as_bytes().trim_ascii_end();
    for (place, word) in packed.iter_mut().zip(letters.split(|byte| *byte == b' ')) {
        *place = word.iter().fold(0, |all, &byte| all << 8 | u64::from(byte));
        count += 1;
    }
    count
}

#[inline(never)]
fn generate<F: Face>(
    face: &mut F,
    length: DiceLength,
    words: &mut Secret<Words>,
) -> Result<Result<bool, DiceRefusal>, Off> {
    let mut throws = Secret(Throws::new());
    while !face.enter_throws(&mut throws, length.minimum())? {
        let rows: [&[u8]; 2] = [b"Go on throwing", b"Forget them"];
        if throws.0.as_bytes().is_empty()
            || matches!(face.choose(b"Forget the throws?", &rows)?, Choice::Row(1))
        {
            return Ok(Ok(false));
        }
    }
    face.wait_for("Making the words.");
    let mut packed = Secret([0; 24]);
    let made = words_from_dice(throws.0.as_bytes(), length, &mut packed.0);
    Ok(made.map(|()| {
        copy_packed(&packed.0, &mut words.0);
        true
    }))
}

#[inline(never)]
pub(crate) fn confirm<F: Face>(
    face: &mut F,
    typed: &mut Secret<Words>,
    stack: usize,
) -> Result<bool, Off> {
    let length = match face.choose(b"How many words?", &[b"12 words", b"24 words", b"Cancel"])? {
        Choice::Row(0) => DiceLength::Twelve,
        Choice::Row(1) => DiceLength::TwentyFour,
        _ => return Ok(false),
    };
    let mut written = Secret(Words::new());
    let made = generate(face, length, &mut written);
    crate::wipe_stack(stack);
    match made? {
        Ok(true) => {}
        Ok(false) => return Ok(false),
        Err(reason) => {
            let title: &[u8] = if reason == DiceRefusal::BadDice {
                b"Bad dice"
            } else {
                b"Refused"
            };
            face.tell(title, true, dice_refusal(reason))?;
            return Ok(false);
        }
    }
    let advice = [
        &b"Hide the screen from"[..],
        b"people and cameras.",
        b"Write the words on",
        b"paper in order.",
        b"There is no other",
        b"copy.",
    ];
    if !matches!(
        face.words_page(PRIVATE, &advice, false, Then::Words)?,
        Key::Next
    ) {
        return Ok(false);
    }
    let count = length.word_count();
    if !show_words(face, &written.0, count, Then::Typing)? {
        return Ok(false);
    }
    loop {
        if !face.enter_words(typed)? {
            return Ok(false);
        }
        let Some(number) = wrong_word(written.0.as_bytes(), typed.0.as_bytes()) else {
            return Ok(true);
        };
        *typed = Secret(Words::new());
        crate::wipe_stack(stack);
        let n = decimal(number as u32);
        let title = Line::<26>::of(&[b"Word ", n.as_bytes(), b" is wrong"]).unwrap_or_default();
        match face.choose(
            title.as_bytes(),
            &[b"See the words again", b"Type them again", b"Cancel"],
        )? {
            Choice::Row(0) => {
                if !show_words(face, &written.0, count, Then::Typing)? {
                    return Ok(false);
                }
            }
            Choice::Row(1) => {}
            _ => return Ok(false),
        }
    }
}

/// The words of a code. The user sees them once and compares them.
#[inline(never)]
pub(crate) fn show_scanned<F: Face>(face: &mut F, words: &Words) -> Result<bool, Off> {
    let advice = [
        &b"Hide the screen from"[..],
        b"people and cameras.",
        b"Then compare the",
        b"words with yours.",
        b"",
        b"",
    ];
    let count = words.as_bytes().split(|byte| *byte == b' ').count() - 1;
    Ok(matches!(
        face.words_page(PRIVATE, &advice, false, Then::Words)?,
        Key::Next
    ) && show_words(face, words, count, Then::Wallet)?)
}

/// `then` is where the last page leads.
#[inline(never)]
fn show_words<F: Face>(face: &mut F, words: &Words, count: usize, then: Then) -> Result<bool, Off> {
    let mut first = 0;
    loop {
        let last = first + ROWS == count;
        let from = decimal(first as u32 + 1);
        let to = decimal((first + ROWS) as u32);
        let title = Line::<26>::of(&[b"Words ", from.as_bytes(), b" to ", to.as_bytes()])
            .unwrap_or_default();
        let mut rows = Secret([Line::<12>::new(); ROWS]);
        let page = words
            .as_bytes()
            .split(|byte| *byte == b' ')
            .skip(first)
            .take(ROWS);
        for (i, (row, word)) in rows.0.iter_mut().zip(page).enumerate() {
            let number = decimal((first + i + 1) as u32);
            // The words stand below each other, also where the numbers get a second digit.
            let gap = &b"   "[..2 + to.as_bytes().len() - number.as_bytes().len()];
            *row = Line::of(&[number.as_bytes(), gap, word]).unwrap_or_default();
        }
        let text = rows.0.each_ref().map(Line::as_bytes);
        let then = if last { then } else { Then::More };
        match face.words_page(title.as_bytes(), &text, first != 0, then)? {
            Key::Cancel => return Ok(false),
            Key::Back => first = first.saturating_sub(ROWS),
            Key::Next if last => return Ok(true),
            Key::Next => first += ROWS,
            _ => {}
        }
    }
}

fn wrong_word(written: &[u8], typed: &[u8]) -> Option<usize> {
    let split = |byte: &u8| *byte == b' ';
    let mut entered = typed.trim_ascii_end().split(split);
    let mut number = 1;
    for word in written.trim_ascii_end().split(split) {
        if entered.next() != Some(word) {
            return Some(number);
        }
        number += 1;
    }
    entered.next().map(|_| number)
}
