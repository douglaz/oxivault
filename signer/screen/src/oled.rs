//! The 128 x 64 display shared by the Mk4 and its simulator.

use crate::{Font, Line, Press, Screen, OLED_BODY, OLED_TITLE, SMALL};
use oxivault_signer_core::{COLUMNS, ROWS, TITLE_COLUMNS};

pub const WIDTH: usize = 128;
pub const HEIGHT: usize = 64;
pub const LEGEND_COLUMNS: usize = 25;
pub(crate) const VISIBLE_SPACE: u8 = 0x7f;
/// The open box used for a space on a review page, in OLED bank columns.
pub const SPACE_BOX: [u8; 6] = [0, 0x60, 0x40, 0x40, 0x60, 0];
const _: () = assert!(TITLE_COLUMNS * OLED_TITLE.step <= WIDTH);
const _: () = assert!(COLUMNS * OLED_BODY.step < WIDTH);
const _: () = assert!(SPACE_BOX.len() == OLED_BODY.step);
const _: () = assert!(2 + LEGEND_COLUMNS * SMALL.step < WIDTH);
const _: () = assert!((ROWS + 2) * 8 == HEIGHT);

/// The four directions on the Mk4's number pad.
pub fn direction(key: Press) -> Press {
    match key {
        Press::Letter(b'5') => Press::Up,
        Press::Letter(b'8') => Press::Down,
        Press::Letter(b'7') => Press::Left,
        Press::Letter(b'9') => Press::Right,
        _ => key,
    }
}

/// Checks native Mk4 key legends as a pair at compile time.
pub(crate) const fn keys(left: &'static [u8], right: &'static [u8]) -> [&'static [u8]; 2] {
    assert!(
        left.len() + right.len() <= LEGEND_COLUMNS,
        "OLED key legends overlap"
    );
    [left, right]
}

/// Draw a text page in eight banks of eight pixels, with one byte for each column.
pub fn draw(screen: &Screen<'_>, mut put: impl FnMut(usize, &[u8; WIDTH])) {
    let left_keys = legend(screen.left);
    let right_keys = legend(screen.right);
    let left_keys = left_keys.as_bytes();
    let right_keys = right_keys.as_bytes();
    assert!(
        screen.title.len() <= TITLE_COLUMNS,
        "OLED title is too long"
    );
    assert!(
        screen.rows.iter().all(|row| row.len() <= COLUMNS),
        "OLED row is too long"
    );
    assert!(
        left_keys.len() + right_keys.len() <= LEGEND_COLUMNS,
        "OLED key legends overlap"
    );

    let mut columns = [if screen.warns { 255 } else { 0 }; WIDTH];
    let title = screen.title;
    let font = if title.len() * SMALL.step <= WIDTH {
        &SMALL
    } else {
        &OLED_TITLE
    };
    let left = (WIDTH - title.len() * font.step) / 2;
    write(&mut columns, left, title, font);
    put(0, &columns);

    for (i, row) in screen.rows.iter().enumerate() {
        columns.fill(if screen.chosen == Some(i) { 255 } else { 0 });
        write(&mut columns, 1, row, &OLED_BODY);
        put(i + 1, &columns);
    }

    columns.fill(0);
    let right_at = WIDTH - 1 - right_keys.len() * SMALL.step;
    write(&mut columns, 1, left_keys, &SMALL);
    write(&mut columns, right_at, right_keys, &SMALL);
    put(HEIGHT / 8 - 1, &columns);
}

fn write(columns: &mut [u8; WIDTH], left: usize, text: &[u8], font: &Font) {
    let step = font.step;
    assert!(left + step * text.len() <= WIDTH);
    for (i, &letter) in text.iter().enumerate() {
        let at = left + i * step;
        if letter == VISIBLE_SPACE && step == SPACE_BOX.len() {
            for (column, ink) in columns[at..at + step].iter_mut().zip(SPACE_BOX) {
                *column ^= ink;
            }
            continue;
        }
        let letter = if matches!(letter, b' '..=b'~') {
            letter
        } else {
            b'?'
        };
        for x in 0..step {
            for y in 0..font.height {
                if font.ink(letter, x, y) {
                    columns[at + x] ^= 1 << y;
                }
            }
        }
    }
}

fn legend(text: &[u8]) -> Line<26> {
    let (key, rest): (&[u8], &[u8]) = match text {
        b"Up, Down" => (b"5/8 move", b""),
        b"Down: more" => (b"8 more", b""),
        b"Cancel twice: back" => (b"X twice: back", b""),
        b"Do not switch off" => (b"Keep USB plugged in", b""),
        _ => {
            if let Some(rest) = text.strip_prefix(b"Cancel: ") {
                (b"X ", rest)
            } else if let Some(rest) = text.strip_prefix(b"Enter: ") {
                (b"OK ", rest)
            } else {
                (b"", text)
            }
        }
    };
    let mut line = Line::new();
    assert!(key.len() + rest.len() <= 26);
    for &letter in key.iter().chain(rest) {
        line.push(letter);
    }
    line
}
