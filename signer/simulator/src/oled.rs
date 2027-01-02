//! Reads the signer's and updater's text from the Mk4's display pixels.

use crate::reader::{squares, CODE_PART};
use crate::Seen;
use oxivault_signer_screen::{
    oled::{HEIGHT, SPACE_BOX, WIDTH},
    OLED_BODY, OLED_TITLE, SMALL,
};
use std::sync::OnceLock;

fn glyphs(step: usize) -> &'static [[u8; 5]; 95] {
    static BODY_GLYPHS: OnceLock<[[u8; 5]; 95]> = OnceLock::new();
    static SMALL_GLYPHS: OnceLock<[[u8; 5]; 95]> = OnceLock::new();
    static NARROW_GLYPHS: OnceLock<[[u8; 5]; 95]> = OnceLock::new();
    let (glyphs, font) = match step {
        step if step == OLED_BODY.step => (&BODY_GLYPHS, &OLED_BODY),
        step if step == OLED_TITLE.step => (&NARROW_GLYPHS, &OLED_TITLE),
        _ => (&SMALL_GLYPHS, &SMALL),
    };
    glyphs.get_or_init(|| {
        core::array::from_fn(|at| {
            core::array::from_fn(|x| {
                (0..font.height).fold(0, |bits, y| {
                    bits | (u8::from(font.ink(b' ' + at as u8, x, y)) << y)
                })
            })
        })
    })
}

fn bank(pixel: &impl Fn(usize, usize) -> bool, row: usize) -> [u8; WIDTH] {
    core::array::from_fn(|x| {
        (0..8).fold(0, |bits, y| bits | (u8::from(pixel(x, 8 * row + y)) << y))
    })
}

fn decode(columns: &[u8], step: usize) -> Option<String> {
    let ink = step.min(5);
    let mut text = String::new();
    for cell in columns.chunks_exact(step) {
        if cell == SPACE_BOX {
            text.push('␣');
            continue;
        }
        if cell[ink..].iter().any(|&b| b != 0) {
            return None;
        }
        let code = glyphs(step).iter().position(|g| g[..ink] == cell[..ink])?;
        text.push((b' ' + code as u8) as char);
    }
    Some(text)
}

fn title(columns: &[u8; WIDTH]) -> Option<String> {
    for len in 1..=26 {
        let step = if 5 * len <= WIDTH { 5 } else { 4 };
        let first = (WIDTH - step * len) / 2;
        let last = first + step * len;
        if columns[..first]
            .iter()
            .chain(&columns[last..])
            .any(|&b| b != 0)
        {
            continue;
        }
        if let Some(text) = decode(&columns[first..last], step) {
            if !text.is_empty() && text.trim() == text {
                return Some(text);
            }
        }
    }
    None
}

fn legend(columns: &[u8; WIDTH]) -> Option<String> {
    for split in 1..WIDTH - 1 {
        let left = 1 + ((split - 1) / 5) * 5;
        let right = WIDTH - 1 - ((WIDTH - 1 - split) / 5) * 5;
        if columns[left..right].iter().any(|&b| b != 0) {
            continue;
        }
        if let (Some(left), Some(right)) = (
            decode(&columns[1..left], 5),
            decode(&columns[right..WIDTH - 1], 5),
        ) {
            return Some(format!("{} {}", left.trim(), right.trim()).trim().into());
        }
    }
    None
}

/// A part of a code has squares at the left, and its texts beside them.
fn part(pixel: &impl Fn(usize, usize) -> bool) -> Option<Seen> {
    let text = |row: usize| {
        let columns: [u8; 60] = core::array::from_fn(|x| {
            (0..8).fold(0, |bits, y| {
                bits | u8::from(pixel(68 + x, 4 + 8 * row + y)) << y
            })
        });
        Some(decode(&columns, 6)?.trim_end().to_string())
    };
    if text(0)? != "Hide this!" {
        return None;
    }
    Some(Seen {
        title: format!("{CODE_PART}{}, {}", text(1)?, text(2)?),
        warns: true,
        rows: squares(12, (1, 1), |x, y| !pixel(x, y)),
        keys: [text(4)?, text(5)?, text(6)?].join(" "),
    })
}

pub fn read_oled(pixel: impl Fn(usize, usize) -> bool) -> Option<Seen> {
    if let Some(part) = part(&pixel) {
        return Some(part);
    }
    let mut head = bank(&pixel, 0);
    let warns = head[0] == 255;
    if warns {
        for column in &mut head {
            *column = !*column;
        }
    }
    let title = title(&head)?;
    let mut rows: [String; 6] = Default::default();
    for (index, row) in rows.iter_mut().enumerate() {
        let mut data = bank(&pixel, index + 1);
        if data[0] == 255 {
            for column in &mut data {
                *column = !*column;
            }
        }
        *row = decode(&data[1..WIDTH - 1], 6)?.trim_end().into();
    }
    let keys = legend(&bank(&pixel, HEIGHT / 8 - 1))?;
    Some(Seen {
        title,
        warns,
        rows,
        keys,
    })
}
