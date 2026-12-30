//! Text and trial pictures for the Mk4's OLED.

use oxivault_signer_q as q;
use oxivault_signer_screen::{Color, Frame, Line, Screen, SMALL};

pub struct Shown;

impl Shown {
    pub fn new() -> Self {
        Shown
    }

    pub fn show(&mut self, display: &mut q::Display, frame: &Frame, mut between: impl FnMut()) {
        for bank in 0..q::HEIGHT / 8 {
            let columns = core::array::from_fn(|x| {
                let mut bits = 0;
                for y in 0..8 {
                    bits |= u8::from(frame.pixel(x, bank * 8 + y) != Color::Black) << y;
                }
                bits
            });
            display.page(bank, &columns);
            between();
        }
    }

    pub fn page(&mut self, display: &mut q::Display, screen: &Screen<'_>) {
        let mut columns = [if screen.warns { 255 } else { 0 }; q::WIDTH];
        let title = screen.title;
        let step = if title.len() * 5 <= q::WIDTH { 5 } else { 4 };
        let left = (q::WIDTH - title.len() * step) / 2;
        write(&mut columns, left, step, title);
        display.page(0, &columns);

        for (i, row) in screen.rows.iter().enumerate() {
            columns.fill(if screen.chosen == Some(i) { 255 } else { 0 });
            let row = match *row {
                b"Up, Down: another" => b"5/8 another file",
                row => row,
            };
            write(&mut columns, 1, 6, row);
            display.page(i + 1, &columns);
        }

        columns.fill(0);
        let left = legend(screen.left);
        let right = legend(screen.right);
        let right_at = q::WIDTH - 1 - right.as_bytes().len() * 5;
        assert!(left.as_bytes().len() * 5 < right_at);
        write(&mut columns, 1, 5, left.as_bytes());
        write(&mut columns, right_at, 5, right.as_bytes());
        display.page(q::HEIGHT / 8 - 1, &columns);
    }
}

fn write(columns: &mut [u8; q::WIDTH], left: usize, step: usize, text: &[u8]) {
    assert!(left + step * text.len() <= q::WIDTH);
    for (i, &letter) in text.iter().enumerate() {
        let letter = if matches!(letter, b' '..=b'~') {
            letter
        } else {
            b'?'
        };
        for x in 0..SMALL.step.min(step) {
            for y in 0..SMALL.height {
                if SMALL.ink(letter, x, y) {
                    columns[left + i * step + x] ^= 1 << y;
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
