//! The picture for the display.

use core::ops::Range;

pub const WIDTH: usize = 320;
pub const HEIGHT: usize = 240;

/// The four colours. The display has more, and the hardware can choose which ones these are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Color {
    Black,
    White,
    /// For warnings.
    Amber,
    /// For what matters less.
    Gray,
}

impl Color {
    pub const ALL: [Color; 4] = [Color::Black, Color::White, Color::Amber, Color::Gray];

    pub fn rgb(self) -> [u8; 3] {
        match self {
            Color::Black => [0, 0, 0],
            Color::White => [255, 255, 255],
            Color::Amber => [255, 176, 0],
            Color::Gray => [176, 176, 176],
        }
    }
}

/// Letters of one size. See `../font/LICENSE`, and `../../scripts/font.py` for where they are from.
pub struct Font {
    glyphs: &'static [u8],
    /// From one letter to the next.
    pub step: usize,
    pub height: usize,
}

/// 26 letters fit in a row.
pub const TITLE: Font = Font {
    glyphs: include_bytes!("../font/title.bin"),
    step: 12,
    height: 24,
};

/// The letters are 16 pixels wide, with an empty column on both sides. One of them is left out, so that
/// 21 letters fit in a row.
pub const BODY: Font = Font {
    glyphs: include_bytes!("../font/body.bin"),
    step: 15,
    height: 32,
};

/// The narrow title and key legends for the Coldcard Mk4's OLED.
pub const SMALL: Font = Font {
    glyphs: include_bytes!("../font/small.bin"),
    step: 5,
    height: 8,
};

/// Narrower OLED titles use all the ink in four columns.
pub const OLED_TITLE: Font = Font {
    glyphs: include_bytes!("../font/oled-title.bin"),
    step: 4,
    height: 8,
};

/// The Mk4 body glyphs have five ink columns, one space and seven ink rows.
pub const OLED_BODY: Font = Font {
    glyphs: include_bytes!("../font/oled.bin"),
    step: 6,
    height: 7,
};

impl Font {
    /// Whether the glyph of a printable ASCII character has ink at this place.
    pub fn ink(&self, letter: u8, x: usize, y: usize) -> bool {
        if letter == crate::oled::VISIBLE_SPACE {
            // The open box on the Mk4. Keep both strokes when sampling every second pixel.
            return y >= self.height / 2
                && y + 2 < self.height
                && x >= 1
                && x + 1 < self.step
                && (x <= 2 || x + 3 >= self.step || y + 4 >= self.height);
        }
        let glyph = (letter - b' ') as usize * self.height;
        let byte = self.glyphs[2 * (glyph + y) + x / 8];
        byte >> (7 - x % 8) & 1 == 1
    }
}

/// Two bits for each pixel, row after row, the leftmost pixel in the highest bits.
pub struct Frame {
    bytes: [u8; WIDTH * HEIGHT / 4],
}

impl Default for Frame {
    fn default() -> Self {
        Self::new()
    }
}

impl Frame {
    pub const fn new() -> Self {
        Frame {
            bytes: [0; WIDTH * HEIGHT / 4],
        }
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Makes this row the same as in the other frame, and tells where it was not: from the first pixel to
    /// the last, give or take three.
    pub fn follow(&mut self, other: &Frame, y: usize) -> Range<usize> {
        let row = y * WIDTH / 4..(y + 1) * WIDTH / 4;
        let (mine, new) = (&mut self.bytes[row.clone()], &other.bytes[row]);
        let differs = |i: &usize| mine[*i] != new[*i];
        let first = (0..new.len()).find(differs);
        let last = (0..new.len()).rfind(differs);
        mine.copy_from_slice(new);
        match (first, last) {
            (Some(first), Some(last)) => 4 * first..4 * (last + 1),
            _ => 0..0,
        }
    }

    pub fn pixel(&self, x: usize, y: usize) -> Color {
        let byte = self.bytes[(y * WIDTH + x) / 4];
        Color::ALL[(byte >> (6 - 2 * (x % 4)) & 3) as usize]
    }

    pub fn set(&mut self, x: usize, y: usize, color: Color) {
        let byte = &mut self.bytes[(y * WIDTH + x) / 4];
        let shift = 6 - 2 * (x % 4);
        *byte = *byte & !(3 << shift) | (color as u8) << shift;
    }

    pub fn fill(&mut self, x: usize, y: usize, width: usize, height: usize, color: Color) {
        for y in y..y + height {
            for x in x..x + width {
                self.set(x, y, color);
            }
        }
    }

    /// Writes printable ASCII from this corner on. The background stays. Other characters and those
    /// behind the edge would be a mistake of the caller: the first show as `?`, and the second panic.
    pub fn write(&mut self, x: usize, y: usize, font: &Font, text: &[u8], color: Color) {
        for (i, &letter) in text.iter().enumerate() {
            let letter = if matches!(letter, b' '..=0x7f) {
                letter
            } else {
                b'?'
            };
            for down in 0..font.height {
                for right in 0..font.step {
                    if font.ink(letter, right, down) {
                        self.set(x + i * font.step + right, y + down, color);
                    }
                }
            }
        }
    }
}
