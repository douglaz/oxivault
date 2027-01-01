//! What a page says, read from the dots of the display: that of the Q, of the Mk4 or of the Maix Cube. Nothing else
//! may be on it. A line that is cut, off the page or over another one cannot be read, and that ends the program.

use crate::reader::{self, QR_CODE};
use crate::{oled, pixels, seen};
use oxivault_signer_buttons::SIDE;
use oxivault_signer_screen::{oled as small, Color, Font, BODY, TITLE, WIDTH};
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

pub struct Look {
    pub title: String,
    pub rows: Vec<String>,
    /// The page of a review and how many there are.
    pub at: Option<(usize, usize)>,
    /// What Enter would take, where the display shows it on white ground.
    pub mark: Option<String>,
}

type Known = HashMap<Vec<u8>, Rc<Look>>;

/// Most frames come again and again, and reading one takes long.
fn known(frame: &[u8], read: fn(&[u8]) -> Look, looks: &RefCell<Known>) -> Rc<Look> {
    if let Some(look) = looks.borrow().get(frame) {
        return look.clone();
    }
    let look = Rc::new(read(frame));
    let mut looks = looks.borrow_mut();
    if looks.len() == 4000 {
        looks.clear();
    }
    looks.insert(frame.to_vec(), look.clone());
    look
}

fn both(numbers: Option<(&str, &str)>) -> Option<(usize, usize)> {
    let (at, count) = numbers?;
    Some((at.parse().ok()?, count.parse().ok()?))
}

fn from_reader(seen: &reader::Seen, at: Option<(usize, usize)>, mark: Option<String>) -> Look {
    Look {
        title: seen.title.clone(),
        rows: seen.rows.to_vec(),
        at,
        mark,
    }
}

pub fn on_q(frame: &[u8]) -> Rc<Look> {
    let seen = seen(frame);
    let numbers = seen.keys.split_whitespace().next();
    let at = both(numbers.and_then(|numbers| numbers.split_once('/')));
    Rc::new(from_reader(&seen, at, None))
}

/// The frame has room for the largest display. Beside a smaller one it must be empty.
fn nothing_beside(dots: &[u8], width: usize, height: usize) {
    let beside = |(i, dot): (usize, &u8)| *dot == 0 || (i % WIDTH < width && i / WIDTH < height);
    assert!(dots.iter().enumerate().all(beside), "beyond the edge");
}

pub fn on_mk4(frame: &[u8]) -> Rc<Look> {
    thread_local!(static LOOKS: RefCell<Known> = RefCell::default());
    LOOKS.with(|looks| known(frame, read_mk4, looks))
}

fn read_mk4(frame: &[u8]) -> Look {
    let dots = pixels(frame);
    nothing_beside(&dots, small::WIDTH, small::HEIGHT);
    let lit = |x: usize, y: usize| dots[y * WIDTH + x] != 0;
    // Only the white border of a code reaches this corner.
    if lit(0, small::HEIGHT - 1) {
        return Look {
            title: QR_CODE.into(),
            rows: vec![],
            at: None,
            mark: None,
        };
    }
    let seen = oled::read_oled(lit).expect("text in its place");
    // The other keys have numbers with a stroke between them as well.
    let numbers = seen.keys.split_once(" X exit").map(|(numbers, _)| numbers);
    let at = both(numbers.and_then(|numbers| numbers.split_once('/')));
    let mark = (0..seen.rows.len()).find(|row| lit(0, 8 * row + 15));
    let mark = mark.map(|row| seen.rows[row].clone());
    from_reader(&seen, at, mark)
}

// ---- The Maix Cube ----

const TOP: usize = 26;
const ROW: usize = 26;
const LEFT: usize = 4;
const BLACK: u8 = Color::Black as u8;
const WHITE: u8 = Color::White as u8;
const AMBER: u8 = Color::Amber as u8;
const GRAY: u8 = Color::Gray as u8;

/// Letters of one size. A column of dots is a number, with the uppermost dot in the lowest bit.
struct Letters {
    height: usize,
    /// From one letter to the next. A large letter has one column more, which it shares with the next one.
    step: usize,
    columns: Vec<Vec<u32>>,
    known: RefCell<HashMap<Vec<u32>, Option<String>>>,
}

impl Letters {
    fn new(font: &Font, every: usize, width: usize, step: usize) -> Self {
        let height = font.height / every;
        let column = |letter: u8, x: usize| {
            let ink = |y: &usize| font.ink(letter, x * every, y * every);
            (0..height).filter(ink).map(|y| 1 << y).sum()
        };
        let glyph = |letter| (0..width).map(|x| column(letter, x)).collect();
        Letters {
            height,
            step,
            columns: (b' '..=b'~').map(glyph).collect(),
            known: RefCell::default(),
        }
    }

    fn glyph(&self, letter: u8) -> &[u32] {
        &self.columns[usize::from(letter - b' ')]
    }

    fn paint(&self, text: &[u8]) -> Vec<u32> {
        let mut line = vec![0; SIDE];
        for (i, &letter) in text.iter().enumerate() {
            for (x, column) in self.glyph(letter).iter().enumerate() {
                line[LEFT + i * self.step + x] |= column;
            }
        }
        line
    }

    fn read(&self, line: Vec<u32>) -> Option<String> {
        let mut known = self.known.borrow_mut();
        if known.len() == 10_000 {
            known.clear();
        }
        let text = known.entry(line);
        text.or_insert_with_key(|line| self.find(line)).clone()
    }

    /// The one text with this ink.
    fn find(&self, line: &[u32]) -> Option<String> {
        let width = self.columns[0].len();
        let mut texts = vec![vec![]];
        for i in 0..=(SIDE - LEFT - width) / self.step {
            let cell = &line[LEFT + i * self.step..][..self.step];
            let mut longer = vec![];
            for text in &texts {
                let before = text.last().map(|before| self.glyph(*before));
                let shared = before.and_then(|before| before.get(self.step));
                let fits = |letter: &u8| {
                    let glyph = self.glyph(*letter);
                    glyph[0] | shared.unwrap_or(&0) == cell[0] && glyph[1..self.step] == cell[1..]
                };
                for letter in (b' '..=b'~').filter(fits) {
                    longer.push([&text[..], &[letter]].concat());
                }
            }
            texts = longer;
        }
        texts.retain(|text| self.paint(text) == line);
        assert!(texts.len() < 2, "two texts look the same");
        Some(String::from_utf8(texts.pop()?).unwrap().trim_end().into())
    }
}

/// The dots of the display, and what is painted again to compare with them.
struct Glass {
    dots: Vec<u8>,
    again: Vec<u8>,
}

impl Glass {
    /// Reads a line, whose ink is of this colour, or black on white ground.
    fn line(&mut self, letters: &Letters, y: usize, color: u8) -> Option<String> {
        let ink: Vec<u8> = self.again[y * SIDE..][..SIDE]
            .iter()
            .map(|ground| if *ground == WHITE { BLACK } else { color })
            .collect();
        let mut line = vec![0; SIDE];
        for down in 0..letters.height {
            let dots = &self.dots[(y + down) * SIDE..][..SIDE];
            for (x, dot) in dots.iter().enumerate() {
                line[x] |= u32::from(*dot == ink[x]) << down;
            }
        }
        let text = letters.read(line.clone())?;
        for down in 0..letters.height {
            let again = &mut self.again[(y + down) * SIDE..][..SIDE];
            for (x, dot) in again.iter_mut().enumerate() {
                if line[x] >> down & 1 == 1 {
                    *dot = ink[x];
                }
            }
        }
        Some(text)
    }
}

pub fn on_cube(frame: &[u8]) -> Rc<Look> {
    thread_local!(static LOOKS: RefCell<Known> = RefCell::default());
    LOOKS.with(|looks| known(frame, read_cube, looks))
}

fn read_cube(frame: &[u8]) -> Look {
    thread_local!(static FONTS: [Letters; 2] =
        [Letters::new(&TITLE, 1, 12, 11), Letters::new(&BODY, 2, 8, 8)]);
    FONTS.with(|[large, small]| read_page(frame, large, small))
}

fn read_page(frame: &[u8], large: &Letters, small: &Letters) -> Look {
    let all = pixels(frame);
    nothing_beside(&all, SIDE, SIDE);
    let rows = all.chunks(WIDTH).take(SIDE);
    let dots: Vec<u8> = rows.flat_map(|row| &row[..SIDE]).copied().collect();
    // A code has the whole page, or all below the title.
    let code = |y: usize| dots[y * SIDE..][..SIDE].iter().all(|dot| *dot == WHITE);
    let (whole, code) = (code(0), code(TOP));
    // A part of a code is narrower, and nothing else is white in this line.
    let part = !code && dots[TOP * SIDE..][..SIDE].contains(&WHITE);
    let a_code = Look {
        title: QR_CODE.into(),
        rows: vec![],
        at: None,
        mark: None,
    };
    if whole {
        return a_code;
    }
    let bar = if dots[0] == AMBER { AMBER } else { GRAY };
    let mut again = vec![BLACK; SIDE * SIDE];
    again[..TOP * SIDE].fill(bar);
    let mut place = None;
    for row in (0..6).filter(|_| !code && !part) {
        // The first dots of a row have only its ground.
        let y = TOP + 2 + row * ROW;
        let ground = dots[y * SIDE..][..SIDE].to_vec();
        if let Some(first) = ground.iter().position(|dot| *dot == WHITE) {
            assert!(place.is_none(), "two marks");
            let width = ground.iter().filter(|dot| **dot == WHITE).count();
            place = Some((row, first, width));
            for y in y..y + ROW {
                again[y * SIDE + first..][..width].fill(WHITE);
            }
        }
    }
    let mut glass = Glass { dots, again };
    let title = glass
        .line(large, 1, BLACK)
        .or_else(|| glass.line(small, 5, BLACK))
        .expect("a title that can be read");
    assert!(!title.is_empty(), "a page without a title");
    let mut line = |letters, y, color| glass.line(letters, y, color).expect("text in its place");
    line(large, 214, AMBER);
    if code {
        return a_code;
    }
    let note = line(small, 188, GRAY);
    if part {
        assert!(title.starts_with(reader::CODE_PART), "{title}");
        return Look { title, ..a_code };
    }
    let rows: Vec<_> = (0..6)
        .map(|row| line(large, TOP + 3 + row * ROW, WHITE))
        .collect();
    assert!(glass.dots == glass.again, "more than text on the page");
    let numbers = note.strip_prefix("Page ");
    let mark = place.map(|(row, first, width)| {
        let from = first.saturating_sub(LEFT - 1) / large.step;
        let letters = rows[row].chars().skip(from).take(width / large.step);
        letters.collect::<String>().trim_end().to_string()
    });
    Look {
        title,
        rows,
        at: both(numbers.and_then(|numbers| numbers.split_once(" of "))),
        mark,
    }
}
