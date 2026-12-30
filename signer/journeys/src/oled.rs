//! Reads the trial firmware's text from the Mk4's display pixels.

use oxivault_signer_screen::SMALL;
use oxivault_signer_simulator::Seen;
use std::sync::OnceLock;
use wltemu::wallet::Frame;

const WIDTH: usize = 128;
const HEIGHT: usize = 64;

fn glyphs() -> &'static [[u8; 5]; 95] {
    static GLYPHS: OnceLock<[[u8; 5]; 95]> = OnceLock::new();
    GLYPHS.get_or_init(|| {
        core::array::from_fn(|at| {
            core::array::from_fn(|x| {
                (0..8).fold(0, |bits, y| {
                    bits | (u8::from(SMALL.ink(b' ' + at as u8, x, y)) << y)
                })
            })
        })
    })
}

fn bank(frame: &Frame<'_>, row: usize) -> [u8; WIDTH] {
    core::array::from_fn(|x| {
        (0..8).fold(0, |bits, y| {
            let pixel = (WIDTH * (8 * row + y) + x) * 4;
            bits | (u8::from(frame.rgba[pixel] >= 128) << y)
        })
    })
}

fn decode(columns: &[u8], step: usize) -> Option<String> {
    let ink = step.min(5);
    let mut text = String::new();
    for cell in columns.chunks_exact(step) {
        if cell[ink..].iter().any(|&b| b != 0) {
            return None;
        }
        let code = glyphs().iter().position(|g| g[..ink] == cell[..ink])?;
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

pub fn read(frame: Frame<'_>) -> Option<Seen> {
    if usize::from(frame.width) != WIDTH || usize::from(frame.height) != HEIGHT {
        return None;
    }
    let mut head = bank(&frame, 0);
    let warns = head[0] == 255;
    if warns {
        for column in &mut head {
            *column = !*column;
        }
    }
    let title = title(&head)?;
    let mut rows: [String; 6] = Default::default();
    for (index, row) in rows.iter_mut().enumerate() {
        let mut data = bank(&frame, index + 1);
        if data[0] == 255 {
            for column in &mut data {
                *column = !*column;
            }
        }
        *row = decode(&data[1..WIDTH - 1], 6)?.trim_end().into();
    }
    let keys = legend(&bank(&frame, 7))?;
    Some(Seen {
        title,
        warns,
        rows,
        keys,
    })
}
