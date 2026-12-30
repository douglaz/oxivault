//! One screen: a title, six rows and what the keys do.

use crate::frame::{Color, BODY, HEIGHT, TITLE, WIDTH};
use crate::{Choice, Event, Frame, Off, Panel, Press};
use oxivault_signer_core::{COLUMNS, ROWS, TITLE_COLUMNS};

/// Where the title and the rows begin.
const TITLE_LEFT: usize = (WIDTH - TITLE_COLUMNS * TITLE.step) / 2;
const LEFT: usize = (WIDTH - COLUMNS * BODY.step) / 2;
const TOP: usize = TITLE.height;
const BOTTOM: usize = TOP + ROWS * BODY.height;
/// The upper left corners of the title, of the first row, and of the line about the keys.
pub const TITLE_AT: (usize, usize) = (TITLE_LEFT, 0);
pub const BODY_AT: (usize, usize) = (LEFT, TOP);
pub const KEYS_AT: (usize, usize) = (TITLE_LEFT, BOTTOM);
/// Beside a QR code, 5 letters fit in a row. This is how far they are from it.
pub const SIDE: usize = 3;
const _: () = assert!(BOTTOM + TITLE.height == HEIGHT);

#[derive(Clone, Copy, Default)]
pub struct Screen<'a> {
    pub title: &'a [u8],
    /// The title in another colour, for warnings and refusals.
    pub warns: bool,
    pub rows: [&'a [u8]; ROWS],
    /// The row that Enter would take.
    pub chosen: Option<usize>,
    /// What the keys do, at the left and the right of the last line.
    pub left: &'a [u8],
    pub right: &'a [u8],
}

pub struct Ui<'a, D> {
    pub device: &'a mut D,
    pub frame: &'a mut Frame,
}

impl Screen<'_> {
    pub(crate) fn draw(&self, frame: &mut Frame) {
        let bar = if self.warns {
            Color::Amber
        } else {
            // Not white, so that a chosen first row stands out.
            Color::Gray
        };
        frame.fill(0, 0, WIDTH, TOP, bar);
        frame.fill(0, TOP, WIDTH, HEIGHT - TOP, Color::Black);
        frame.write(TITLE_LEFT, 0, &TITLE, self.title, Color::Black);
        for (i, row) in self.rows.iter().enumerate() {
            let y = TOP + i * BODY.height;
            let chosen = self.chosen == Some(i);
            if chosen {
                frame.fill(0, y, WIDTH, BODY.height, Color::White);
            }
            let color = if chosen { Color::Black } else { Color::White };
            frame.write(LEFT, y, &BODY, row, color);
        }
        frame.write(TITLE_LEFT, BOTTOM, &TITLE, self.left, Color::Gray);
        let right = WIDTH - TITLE_LEFT - self.right.len() * TITLE.step;
        frame.write(right, BOTTOM, &TITLE, self.right, Color::Gray);
    }
}

impl<D: Panel> Ui<'_, D> {
    pub fn show(&mut self, screen: &Screen<'_>) {
        self.device.show_screen(self.frame, screen);
    }

    pub fn menu_key(&mut self) -> Result<Press, Off> {
        let key = self.key()?;
        Ok(self.device.menu_key(key))
    }

    /// The next key. Whatever the scanner reads meanwhile is not wanted.
    pub fn key(&mut self) -> Result<Press, Off> {
        loop {
            if let Event::Key(press) = self.device.wait()? {
                return Ok(press);
            }
        }
    }

    /// A picture that the codes have drawn at the left, and short texts beside it.
    pub fn show_code(&mut self, rows: &[&[u8]]) {
        let width = WIDTH - HEIGHT;
        self.frame.fill(HEIGHT, 0, width, HEIGHT, Color::Black);
        for (i, row) in rows.iter().enumerate() {
            let (x, y) = (HEIGHT + SIDE, i * BODY.height);
            self.frame.write(x, y, &BODY, row, Color::White);
        }
        self.device.show(self.frame);
    }

    /// A message that the user has read when a key is pressed.
    pub fn tell(&mut self, title: &[u8], warns: bool, text: &str) -> Result<(), Off> {
        self.show(&Screen {
            title,
            warns,
            rows: wrap(text),
            right: b"Enter: go on",
            ..Screen::default()
        });
        while !matches!(self.key()?, Press::Enter | Press::Cancel) {}
        Ok(())
    }

    /// Says what goes on while nobody looks at the keys.
    pub fn wait_for(&mut self, text: &str) {
        self.show(&Screen {
            title: b"One moment",
            rows: wrap(text),
            ..Screen::default()
        });
    }

    pub fn choose(&mut self, title: &[u8], rows: &[&[u8]]) -> Result<Choice, Off> {
        let mut chosen = 0usize;
        loop {
            let top = chosen.saturating_sub(ROWS - 1);
            let visible = &rows[top..rows.len().min(top + ROWS)];
            let mut screen = Screen {
                title,
                chosen: Some(chosen - top),
                left: if top + ROWS < rows.len() {
                    b"Down: more"
                } else {
                    b"Up, Down"
                },
                right: b"Enter: choose",
                ..Screen::default()
            };
            screen.rows[..visible.len()].copy_from_slice(visible);
            self.show(&screen);
            match self.menu_key()? {
                Press::Up => chosen = chosen.saturating_sub(1),
                Press::Down if chosen + 1 < rows.len() => chosen += 1,
                Press::Enter => return Ok(Choice::Row(chosen)),
                Press::Cancel => return Ok(Choice::Cancel),
                _ => {}
            }
        }
    }
}

/// Puts words into rows. All sentences of this crate fit, which a test checks.
pub fn wrap(text: &str) -> [&[u8]; ROWS] {
    let mut rows = [&b""[..]; ROWS];
    let mut rest = text;
    for row in &mut rows {
        let end = if rest.len() <= COLUMNS {
            rest.len()
        } else {
            rest[..=COLUMNS].rfind(' ').unwrap_or(COLUMNS)
        };
        *row = &rest.as_bytes()[..end];
        rest = rest[end..].trim_start();
    }
    assert!(rest.is_empty(), "this does not fit on a screen");
    rows
}
