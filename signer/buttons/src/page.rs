//! One page: a title, six rows, a line about the page, and what Enter does.

use oxivault_signer_core::{COLUMNS, ROWS, TITLE_COLUMNS};
use oxivault_signer_screen::{Color, Font, Frame, BODY, TITLE};

/// The display is a square of so many dots, in the upper left corner of the frame.
pub const SIDE: usize = 240;
/// The rows begin here, and a QR code may take the place from here to the line about Enter.
pub(super) const TOP: usize = 26;
pub(super) const BOTTOM: usize = 212;
const ROW: usize = 26;
/// Where the picture of a camera goes: its left and upper edge, and its side.
pub const VIEW: [usize; 3] = [40, TOP, 160];
const LEFT: usize = 4;
const NOTE: usize = 188;

/// Letters of a font, or of every second dot of one.
struct Letters {
    font: &'static Font,
    every: usize,
    width: usize,
    /// From one letter to the next.
    step: usize,
}

/// 21 letters go into a row. The edges of a few signs share a column with their neighbour.
const LARGE: Letters = Letters {
    font: &TITLE,
    every: 1,
    width: 12,
    step: 11,
};
/// For the few titles with more letters, and for the line about the page.
const SMALL: Letters = Letters {
    font: &BODY,
    every: 2,
    width: 8,
    step: 8,
};
const _: () = assert!(LEFT + (COLUMNS - 1) * LARGE.step + LARGE.width <= SIDE);
const _: () = assert!(LEFT + TITLE_COLUMNS * SMALL.step <= SIDE);
const _: () = assert!(TOP + 2 + ROWS * ROW <= NOTE && NOTE + 16 <= BOTTOM);
const _: () = assert!(VIEW[1] + VIEW[2] <= NOTE);

impl Letters {
    fn write(&self, frame: &mut Frame, x: usize, y: usize, text: &[u8], color: Color) {
        assert!(LEFT + text.len() * self.step <= SIDE, "a line is too long");
        for (i, &letter) in text.iter().enumerate() {
            let letter = if matches!(letter, b' '..=0x7f) {
                letter
            } else {
                b'?'
            };
            for down in 0..self.font.height / self.every {
                for right in 0..self.width {
                    if self.font.ink(letter, right * self.every, down * self.every) {
                        frame.set(x + i * self.step + right, y + down, color);
                    }
                }
            }
        }
    }
}

/// The digits, the signs, the space and the way back.
const MOST: usize = 44;

/// What can be marked, in the order in which Next goes.
pub(super) struct Cells<'a> {
    cells: [Cell<'a>; MOST],
    count: usize,
}

#[derive(Clone, Copy)]
struct Cell<'a> {
    row: u8,
    column: u8,
    /// How many letters are marked.
    width: u8,
    label: &'a [u8],
}

impl<'a> Cells<'a> {
    pub fn count(&self) -> usize {
        self.count
    }

    pub fn at(&mut self, row: usize, column: usize, width: usize, label: &'a [u8]) {
        assert!(
            row < ROWS && column + label.len().max(width) <= COLUMNS,
            "a cell is off the page"
        );
        self.cells[self.count] = Cell {
            row: row as u8,
            column: column as u8,
            width: width as u8,
            label,
        };
        self.count += 1;
    }

    /// The whole row.
    pub fn row(&mut self, row: usize, label: &'a [u8]) {
        self.at(row, 0, COLUMNS, label);
    }

    /// Single letters from this row on, with a space between them.
    pub fn letters(&mut self, row: usize, letters: &'a [u8]) {
        for (i, letter) in letters.chunks(1).enumerate() {
            let across = COLUMNS.div_ceil(2);
            self.at(row + i / across, i % across * 2, 1, letter);
        }
    }

    /// Behind what is in this row already.
    pub fn words(&mut self, row: usize, labels: &[&'a [u8]]) {
        for label in labels {
            let before = self.cells[..self.count].last();
            let column = match before {
                Some(cell) if usize::from(cell.row) == row => {
                    usize::from(cell.column) + cell.label.len() + 2
                }
                _ => 0,
            };
            self.at(row, column, label.len(), label);
        }
    }

    fn draw(&self, frame: &mut Frame) {
        for cell in &self.cells[..self.count] {
            cell.draw(frame, Color::White);
        }
    }

    pub fn mark(&self, marked: usize, frame: &mut Frame) {
        let cell = &self.cells[marked];
        let (x, y) = cell.corner();
        let (left, width) = match usize::from(cell.width) {
            COLUMNS => (0, SIDE),
            letters => (x - 1, letters * LARGE.step + 3),
        };
        frame.fill(left, y, width, ROW, Color::White);
        cell.draw(frame, Color::Black);
    }
}

impl Cell<'_> {
    fn corner(&self) -> (usize, usize) {
        let (column, row) = (usize::from(self.column), usize::from(self.row));
        (LEFT + column * LARGE.step, TOP + 2 + row * ROW)
    }

    fn draw(&self, frame: &mut Frame, color: Color) {
        let (x, y) = self.corner();
        LARGE.write(frame, x, y + 1, self.label, color);
    }
}

pub(super) struct Page<'a> {
    title: &'a [u8],
    /// The title in another colour, for warnings and refusals.
    pub warns: bool,
    rows: [&'a [u8]; ROWS],
    note: &'a [u8],
    enter: &'a [u8],
    pub cells: Cells<'a>,
}

/// On white, where only data of a code is above it.
pub(super) fn below_code(frame: &mut Frame, text: &[u8]) {
    SMALL.write(frame, 68, SIDE - 18, text, Color::Black);
}

impl<'a> Page<'a> {
    pub fn new(title: &'a [u8], rows: [&'a [u8]; ROWS], note: &'a [u8], enter: &'a [u8]) -> Self {
        const NONE: Cell<'_> = Cell {
            row: 0,
            column: 0,
            width: 0,
            label: b"",
        };
        Page {
            title,
            warns: false,
            rows,
            note,
            enter,
            cells: Cells {
                cells: [NONE; MOST],
                count: 0,
            },
        }
    }

    /// Paints every dot of the display.
    pub fn draw(&self, frame: &mut Frame) {
        let bar = if self.warns {
            Color::Amber
        } else {
            Color::Gray
        };
        frame.fill(0, 0, SIDE, TOP, bar);
        frame.fill(0, TOP, SIDE, SIDE - TOP, Color::Black);
        if self.title.len() <= COLUMNS {
            LARGE.write(frame, LEFT, 1, self.title, Color::Black);
        } else {
            SMALL.write(frame, LEFT, 5, self.title, Color::Black);
        }
        for (i, row) in self.rows.iter().enumerate() {
            LARGE.write(frame, LEFT, TOP + 3 + i * ROW, row, Color::White);
        }
        self.cells.draw(frame);
        SMALL.write(frame, LEFT, NOTE, self.note, Color::Gray);
        LARGE.write(frame, LEFT, BOTTOM + 2, self.enter, Color::Amber);
    }
}
