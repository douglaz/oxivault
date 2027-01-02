//! Reads the text back from the pixels of a frame.

use crate::pixels;
use oxivault_signer_screen::{
    Color, Font, ADDRESS_QR_TEXT_AT, BODY, BODY_AT, HEIGHT, KEYS_AT, SIDE, TITLE, TITLE_AT, WIDTH,
};
use std::cell::RefCell;
use std::collections::HashMap;

/// The text on a frame, without the spaces at the ends of the lines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seen {
    pub title: String,
    pub warns: bool,
    pub rows: [String; 6],
    /// The last line, which says what the keys do.
    pub keys: String,
}

/// The title of a frame with a QR code, which has none. The rows are the ones beside the code, and the
/// code itself is not read.
pub const QR_CODE: &str = "(QR code)";

/// What the title of a part of a code begins with. Its rows are the rows of squares, `#` for a black one.
pub const CODE_PART: &str = "Hide this: ";

/// The squares of a part, as large as its upper left corner says. `black` tells what is at a place.
pub(crate) fn squares(
    pixels: usize,
    (left, top): (usize, usize),
    black: impl Fn(usize, usize) -> bool,
) -> [String; 6] {
    let corner = |x: usize, y: usize| (left + x * pixels, top + y * pixels);
    let black = |(x, y): (usize, usize), further: usize| black(x + further, y + further);
    core::array::from_fn(|y| {
        // Behind each square there is a white corner, and nothing white beyond the edge of the code.
        let inside = (0..5).take_while(|x| y < 5 && !black(corner(x + 1, y + 1), 0));
        inside
            .map(|x| [".", "#"][usize::from(black(corner(x, y), 2))])
            .collect()
    })
}

/// Nothing, if something on the frame is no text in its place.
pub fn read(frame: &[u8]) -> Option<Seen> {
    let pixels = pixels(frame);
    let line = |(x, y): (usize, usize), font: &Font, count: usize| -> Option<String> {
        let letters = (0..count).map(|i| letter(&pixels, x + i * font.step, y, font));
        Some(letters.collect::<Option<String>>()?.trim_end().into())
    };
    let mut rows: [String; 6] = Default::default();
    // Nothing else is white in this corner.
    if pixels[0] == Color::White as u8 {
        if pixels[HEIGHT - 1] == Color::Black as u8 {
            let (x, top) = ADDRESS_QR_TEXT_AT;
            for (i, row) in rows.iter_mut().enumerate() {
                *row = line((x, top + i * TITLE.height), &TITLE, 14)?;
            }
            return Some(Seen {
                title: QR_CODE.into(),
                warns: false,
                rows,
                keys: line(KEYS_AT, &TITLE, 26)?,
            });
        }
        let mut beside = (0..7).map(|i| line((HEIGHT + SIDE, i * BODY.height), &BODY, 5));
        for row in &mut rows {
            *row = beside.next()??;
        }
        return Some(Seen {
            title: QR_CODE.into(),
            warns: false,
            rows,
            keys: beside.next()??,
        });
    }
    let title = line(TITLE_AT, &TITLE, 26)?;
    if title.starts_with(CODE_PART) {
        rows = squares(38, (64, BODY_AT.1), |x, y| {
            pixels[y * WIDTH + x] == Color::Black as u8
        });
    } else {
        for (i, row) in rows.iter_mut().enumerate() {
            let (x, y) = BODY_AT;
            *row = line((x, y + i * BODY.height), &BODY, 21)?;
        }
    }
    Some(Seen {
        title,
        warns: pixels[0] == Color::Amber as u8,
        rows,
        keys: line(KEYS_AT, &TITLE, 26)?,
    })
}

/// The character at a place. The same few come again and again, and finding one takes long.
fn letter(pixels: &[u8], x: usize, y: usize, font: &Font) -> Option<char> {
    type Known = HashMap<(usize, Vec<u8>), Option<char>>;
    thread_local!(static KNOWN: RefCell<Known> = RefCell::default());
    let row = |down| &pixels[(y + down) * WIDTH + x..][..font.step];
    let cell = (0..font.height).flat_map(row).copied().collect();
    KNOWN.with_borrow_mut(|known| {
        let cell = known.entry((font.step, cell));
        *cell.or_insert_with_key(|(_, cell)| find(cell, font))
    })
}

/// The one character whose ink is exactly where these pixels have one colour, and all others have
/// another one.
fn find(cell: &[u8], font: &Font) -> Option<char> {
    let at = |right: usize, down: usize| cell[down * font.step + right];
    let paper = at(0, 0);
    let places =
        || (0..font.height).flat_map(|down| (0..font.step).map(move |right| (right, down)));
    let mut fits = (b' '..=0x7f).filter(|&letter| {
        // The first pixel may be ink.
        let paper = if font.ink(letter, 0, 0) {
            places().map(|(r, d)| at(r, d)).find(|c| *c != paper)
        } else {
            Some(paper)
        };
        let mut ink = None;
        places().all(|(right, down)| {
            let color = at(right, down);
            if font.ink(letter, right, down) {
                Some(color) != paper && *ink.get_or_insert(color) == color
            } else {
                Some(color) == paper
            }
        })
    });
    let letter = fits.next()?;
    assert!(fits.next().is_none(), "two characters look the same");
    Some(if letter == 0x7f {
        '␣'
    } else {
        letter as char
    })
}
