//! Areas, colours, letters and buttons.

use crate::Glass;
use oxivault_signer_screen::{Font, BODY, TITLE};

pub const WIDTH: usize = 480;
pub const HEIGHT: usize = 800;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Area {
    pub x: usize,
    pub y: usize,
    pub width: usize,
    pub height: usize,
}

impl Area {
    pub const ALL: Area = Area::new(0, 0, WIDTH, HEIGHT);

    pub const fn new(x: usize, y: usize, width: usize, height: usize) -> Self {
        Area {
            x,
            y,
            width,
            height,
        }
    }

    /// Area `i` of `count` in a row across the display.
    pub const fn beside(i: usize, count: usize, y: usize, height: usize) -> Self {
        let width = (WIDTH - EDGE * 2 - GAP * (count - 1)) / count;
        Area::new(EDGE + i * (width + GAP), y, width, height)
    }

    fn holds(&self, x: usize, y: usize) -> bool {
        (self.x..self.x + self.width).contains(&x) && (self.y..self.y + self.height).contains(&y)
    }
}

pub const EDGE: usize = 8;
pub const GAP: usize = 8;
/// 9.1 mm.
pub const HIGH: usize = 84;
/// Where the last row of buttons begins.
pub const LAST: usize = HEIGHT - EDGE - HIGH;

/// Red, green and blue in 5, 6 and 5 bits.
pub type Color = u16;
pub const BLACK: Color = 0x0000;
pub const WHITE: Color = 0xFFFF;
pub const AMBER: Color = 0xFD80;
pub const SILVER: Color = 0xB596;
/// Buttons.
pub const SLATE: Color = 0x3A0A;
pub const BLUE: Color = 0x1B37;
/// Only for the button that signs.
pub const GREEN: Color = 0x0480;
/// A key that leads nowhere.
pub const DARK: Color = 0x1082;
pub const DIM: Color = 0x52AA;

/// Letters of a font, with pixels of some size.
#[derive(Clone, Copy)]
pub struct Letters {
    font: &'static Font,
    scale: usize,
    /// From one letter to the next.
    pub step: usize,
}

/// 21 letters of 2.4x5.2 mm go into a row. The edges of a few signs share a column with their neighbour.
pub const BIG: Letters = Letters {
    font: &TITLE,
    scale: 2,
    step: 22,
};
/// 31 letters go into a row.
pub const SMALL: Letters = Letters {
    font: &BODY,
    scale: 1,
    step: BODY.step,
};

impl Letters {
    pub const fn height(&self) -> usize {
        self.font.height * self.scale
    }

    pub fn write<G: Glass>(&self, glass: &mut G, x: usize, y: usize, text: &[u8], color: Color) {
        let width = self.font.step;
        for (i, &letter) in text.iter().enumerate() {
            let letter = if matches!(letter, b' '..=b'~') {
                letter
            } else {
                b'?'
            };
            for down in 0..self.font.height {
                let mut right = 0;
                while right < width {
                    let start = right;
                    while right < width && self.font.ink(letter, right, down) {
                        right += 1;
                    }
                    if right > start {
                        let area = Area::new(
                            x + i * self.step + start * self.scale,
                            y + down * self.scale,
                            (right - start) * self.scale,
                            self.scale,
                        );
                        glass.fill(area, color);
                    }
                    right += 1;
                }
            }
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct Button<'a> {
    pub area: Area,
    pub label: &'a [u8],
    pub look: Look,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Look {
    #[default]
    Plain,
    /// The usual way on.
    Main,
    Sign,
    /// A key that cannot be touched now.
    Off,
    /// The label begins at the left and goes on in the next row.
    Listed,
}

impl Button<'_> {
    pub fn draw<G: Glass>(&self, glass: &mut G, held: bool) {
        let Area {
            x,
            y,
            width,
            height,
        } = self.area;
        let (back, ink) = match self.look {
            _ if held => (WHITE, BLACK),
            Look::Plain | Look::Listed => (SLATE, WHITE),
            Look::Main => (BLUE, WHITE),
            Look::Sign => (GREEN, WHITE),
            Look::Off => (DARK, DIM),
        };
        glass.fill(self.area, back);
        if self.look == Look::Listed {
            let columns = (width - 2 * GAP) / SMALL.step;
            let rows = self.label.len().div_ceil(columns).max(1);
            let top = y + (height - rows * SMALL.height()) / 2;
            for (i, row) in self.label.chunks(columns).enumerate() {
                SMALL.write(glass, x + GAP, top + i * SMALL.height(), row, ink);
            }
            return;
        }
        let letters = if self.label.len() * BIG.step + GAP <= width {
            BIG
        } else {
            SMALL
        };
        let left = x + (width - self.label.len() * letters.step) / 2;
        let top = y + (height - letters.height()) / 2;
        letters.write(glass, left, top, self.label, ink);
    }
}

/// The buttons of a page, which are known by their number.
pub struct Buttons<'a> {
    buttons: [Button<'a>; 40],
    count: usize,
}

impl<'a> Buttons<'a> {
    pub fn new() -> Self {
        Buttons {
            buttons: [Button::default(); 40],
            count: 0,
        }
    }

    /// Adds a button and gives its number.
    pub fn add(&mut self, area: Area, label: &'a [u8], look: Look) -> usize {
        self.buttons[self.count] = Button { area, label, look };
        self.count += 1;
        self.count - 1
    }

    pub fn all(&self) -> &[Button<'a>] {
        &self.buttons[..self.count]
    }

    pub fn at(&self, x: usize, y: usize) -> Option<usize> {
        self.all()
            .iter()
            .position(|b| b.look != Look::Off && b.area.holds(x, y))
    }

    pub fn draw<G: Glass>(&self, glass: &mut G) {
        for button in self.all() {
            button.draw(glass, false);
        }
    }
}
