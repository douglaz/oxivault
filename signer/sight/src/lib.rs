//! Reads the QR codes in a grey picture (ISO/IEC 18004), for a device whose camera gives no more than that.
//!
//! The order of the work, and the way to put a grid over a code that is seen from the side, are those of quirc by
//! Daniel Beer (ISC licence, `THIRD-PARTY.md`). Written anew here, without a heap and with whole numbers only.
//!
//! Anybody can hold anything in front of a camera. So every loop has an end that the size of the picture sets, or
//! a constant, and not what is in it. What comes out is text from a stranger, and its reader has to treat it so.
#![no_std]
#![forbid(unsafe_code)]

mod code;
mod grid;

use code::Memory;
use core::cell::Cell;
use grid::Grid;

/// A picture has so many rows, and so many dots in each of them.
pub const SIDE: usize = 480;
/// The longest text. So many letters fit into the largest code.
pub const LETTERS: usize = 4296;

/// Each block of so many dots a side has its own limit between light and dark.
const BLOCK: usize = 8;
const BLOCKS: usize = SIDE / BLOCK;
/// The limit is the mean brightness up to so many blocks away.
const AROUND: usize = 7;

const ROWS: usize = 3;

/// The three large squares in the corners of a code are its finders. A picture can have more of them, and things
/// that look like one.
const FINDERS: usize = 32;
/// How many groups of three may be a code.
const TRIES: usize = 8;

/// A place in the picture, in sixteenths of a dot.
#[derive(Clone, Copy)]
struct Place {
    x: i32,
    y: i32,
}

/// The dots of a picture: their brightness first, and then 1 for a dark one and 0 for a light one.
struct Dots([u8; SIDE * SIDE]);

impl Dots {
    fn dark(&self, x: i32, y: i32) -> bool {
        let inside = 0..SIDE as i32;
        inside.contains(&x) && inside.contains(&y) && self.0[y as usize * SIDE + x as usize] != 0
    }

    fn dark_at(&self, place: Place) -> bool {
        self.dark(place.x >> 4, place.y >> 4)
    }

    /// How long the dark centre, the light ring and the dark ring are on a way from a dark dot.
    fn rings(&self, x: i32, y: i32, step: (i32, i32), longest: i32) -> Option<[i32; 3]> {
        let (mut runs, mut ring) = ([0; 3], 0);
        for k in 1..=3 * longest {
            if self.dark(x + k * step.0, y + k * step.1) == (ring == 1) {
                ring += 1;
                if ring == 3 {
                    return Some(runs);
                }
            }
            runs[ring] += 1;
        }
        None
    }

    /// The middle of a finder on the line through this dot, in sixteenths from it, and the finder's width there.
    fn middle(&self, x: i32, y: i32, step: (i32, i32), longest: i32) -> Option<(i32, i32)> {
        let back = self.rings(x, y, (-step.0, -step.1), longest)?;
        let ahead = self.rings(x, y, step, longest)?;
        let runs = [back[2], back[1], back[0] + 1 + ahead[0], ahead[1], ahead[2]];
        Some(((ahead[0] + 1 - back[0]) * 8, width(&runs)?))
    }
}

/// The sum, if these are dark, light, dark, light and dark as 1, 1, 3, 1 and 1.
fn width(runs: &[i32; 5]) -> Option<i32> {
    let width = runs.iter().sum::<i32>();
    let module = width * 16 / 7;
    let near = |run: i32, modules: i32| {
        (run * 16 - modules * module).abs() <= module * modules.min(2) * 5 / 8 + 8
    };
    let all = near(runs[2], 3) && [0, 1, 3, 4].iter().all(|&i| near(runs[i], 1));
    (width >= 7 && all).then_some(width)
}

#[derive(Clone, Copy)]
struct Finder {
    middle: Place,
    /// In dots, on a row or a column.
    width: i32,
    /// On how many rows it was found.
    seen: i32,
}

const NOWHERE: Finder = Finder {
    middle: Place { x: 0, y: 0 },
    width: 0,
    seen: 0,
};

/// Three finders that may belong to one code: top left, top right and bottom left.
#[derive(Clone, Copy)]
struct Corners {
    finders: [usize; 3],
    /// How far they are from two sides of a square.
    odd: i64,
}

/// A whole code whose text is no letters or digits, or too long.
#[derive(Debug, PartialEq, Eq)]
pub struct Strange;

/// The memory for one picture and its codes.
pub struct Sight {
    dots: Dots,
    /// The brightness of all blocks above and to the left.
    sums: [[u32; BLOCKS + 1]; BLOCKS + 1],
    /// Below which brightness a dot is dark, for the blocks of a row.
    limits: [i32; BLOCKS],
    finders: [Finder; FINDERS],
    found: usize,
    corners: [Corners; TRIES],
    tries: usize,
    next: usize,
    length: usize,
    /// Whether a dot counts as darker than it is if those next to it are lighter, and the other way round. This
    /// takes back some blur, but makes noise worse. It changes after each picture without a code.
    sharp: bool,
    /// No code was found yet in this picture.
    blind: bool,
    /// The last rows of the picture before they were divided.
    rows: [[u8; SIDE]; ROWS],
    memory: Memory,
}

impl Sight {
    #[allow(clippy::new_without_default)]
    pub const fn new() -> Self {
        Sight {
            dots: Dots([0; SIDE * SIDE]),
            sums: [[0; BLOCKS + 1]; BLOCKS + 1],
            limits: [0; BLOCKS],
            finders: [NOWHERE; FINDERS],
            found: 0,
            corners: [Corners {
                finders: [0; 3],
                odd: 0,
            }; TRIES],
            tries: 0,
            next: 0,
            length: 0,
            sharp: false,
            blind: false,
            rows: [[0; SIDE]; ROWS],
            memory: Memory::new(),
        }
    }

    /// Forgets the picture and all that came from it.
    pub fn wipe(&mut self) {
        self.dots.0.fill(0);
        self.sums = [[0; BLOCKS + 1]; BLOCKS + 1];
        self.limits = [0; BLOCKS];
        self.finders = [NOWHERE; FINDERS];
        self.found = 0;
        self.tries = 0;
        self.next = 0;
        self.length = 0;
        self.rows = [[0; SIDE]; ROWS];
        self.memory.wipe();
    }

    /// Takes a picture, and looks where codes may be. `row` gives the brightness of each dot in a row. `go_on` is
    /// called all the time, and ends the work by false.
    // Not a part of its caller, which may be built for its size and not for its speed.
    #[inline(never)]
    pub fn look(
        &mut self,
        row: &mut dyn FnMut(usize, &mut [u8]),
        go_on: &mut dyn FnMut() -> bool,
    ) -> bool {
        (self.found, self.tries, self.next, self.blind) = (0, 0, 0, true);
        self.sums = [[0; BLOCKS + 1]; BLOCKS + 1];
        for (y, dots) in self.dots.0.as_chunks_mut::<SIDE>().0.iter_mut().enumerate() {
            row(y, dots);
            for (block, sum) in dots
                .as_chunks::<BLOCK>()
                .0
                .iter()
                .zip(&mut self.sums[y / BLOCK + 1][1..])
            {
                *sum += block.iter().map(|&dot| u32::from(dot)).sum::<u32>();
            }
            if !go_on() {
                return false;
            }
        }
        for y in 1..=BLOCKS {
            for x in 1..=BLOCKS {
                self.sums[y][x] +=
                    self.sums[y][x - 1] + self.sums[y - 1][x] - self.sums[y - 1][x - 1];
            }
        }
        for y in 0..SIDE {
            self.divide(y);
            if !go_on() {
                return false;
            }
        }
        for y in 0..SIDE as i32 {
            self.scan(y);
            if !go_on() {
                return false;
            }
        }
        self.group();
        true
    }

    /// The text that [`Sight::next`] found last.
    pub fn text(&self) -> &[u8] {
        self.memory.text(self.length)
    }

    /// Looks for the next code in the picture. Its text is in [`Sight::text`].
    pub fn next(&mut self, go_on: &mut dyn FnMut() -> bool) -> Option<Result<(), Strange>> {
        let over = Cell::new(false);
        let go_on = &mut || {
            over.set(over.get() || !go_on());
            !over.get()
        };
        while self.next < self.tries && !over.get() {
            let corners = self.corners[self.next].finders;
            self.next += 1;
            let finders = corners.map(|i| self.finders[i]);
            // A finder belongs to one code only.
            if finders.iter().any(|finder| finder.seen == 0) {
                continue;
            }
            let Some(mut grid) = Grid::find(&self.dots, finders.map(|finder| finder.middle), go_on)
            else {
                continue;
            };
            let mut text = self.memory.read(&self.dots, &grid);
            if text.is_none() && grid.refine(&self.dots, go_on) {
                text = self.memory.read(&self.dots, &grid);
            }
            if let Some(text) = text {
                for i in corners {
                    self.finders[i].seen = 0;
                }
                self.blind = false;
                return Some(text.map(|length| self.length = length));
            }
        }
        self.sharp ^= core::mem::take(&mut self.blind);
        None
    }

    /// Decides which dots of this row are dark.
    fn divide(&mut self, y: usize) {
        let (top, bottom) = around(y / BLOCK);
        let (from, here) = (y * SIDE, &mut self.rows[y % ROWS]);
        here.copy_from_slice(&self.dots.0[from..][..SIDE]);
        let here = &self.rows[y % ROWS];
        let above = &self.rows[y.saturating_sub(2) % ROWS];
        let (now, below) = self.dots.0[from..].split_at_mut(SIDE);
        let below = below.get(SIDE..2 * SIDE).unwrap_or(here);
        for (x, dots) in now.as_chunks_mut::<BLOCK>().0.iter_mut().enumerate() {
            if y.is_multiple_of(BLOCK) {
                let (left, right) = around(x);
                let sum = self.sums[bottom][right] + self.sums[top][left]
                    - self.sums[top][right]
                    - self.sums[bottom][left];
                let mean = (sum / ((bottom - top) * (right - left) * BLOCK * BLOCK) as u32) as i32;
                // So that even paper is light.
                self.limits[x] = mean - (mean / 16).max(3);
            }
            let limit = self.limits[x];
            for (i, dot) in (x * BLOCK..).zip(dots) {
                let mut light = i32::from(*dot);
                if self.sharp {
                    let next = [
                        here[i.saturating_sub(2)],
                        here[(i + 2).min(SIDE - 1)],
                        above[i],
                        below[i],
                    ];
                    light += light - next.map(i32::from).iter().sum::<i32>() / 4;
                }
                *dot = u8::from(light < limit);
            }
        }
    }

    /// Looks for dark, light, dark, light and dark as 1, 1, 3, 1 and 1 in this row, as in the middle of a finder.
    fn scan(&mut self, y: i32) {
        let (mut runs, mut dark) = ([0; 5], 0);
        let mut row = [0; SIDE];
        row.copy_from_slice(&self.dots.0[y as usize * SIDE..][..SIDE]);
        for (x, now) in (0..).zip(row) {
            if now != dark {
                if dark != 0 && runs[0] != 0 {
                    if let Some(width) = width(&runs) {
                        self.finder(x - runs[4] - runs[3] - runs[2] / 2 - 1, y, width);
                    }
                }
                runs.copy_within(1.., 0);
                runs[4] = 0;
                dark = now;
            }
            runs[4] += 1;
        }
    }

    /// Notes a finder around this dot, if it also looks like one in its column.
    fn finder(&mut self, x: i32, y: i32, across: i32) -> Option<()> {
        let (down, high) = self.dots.middle(x, y, (0, 1), across)?;
        let y = y * 16 + down;
        let (aside, wide) = self.dots.middle(x, y >> 4, (1, 0), across)?;
        if (high - wide).abs() * 3 > high.max(wide) + 9 {
            return None;
        }
        let middle = Place {
            x: x * 16 + aside,
            y,
        };
        // Most of what looks like one by chance does so on two lines only.
        for step in [(1, 1), (1, -1)] {
            self.dots.middle(middle.x >> 4, y >> 4, step, across)?;
        }
        let same = |other: &&mut Finder| {
            let away = (other.middle.x - middle.x)
                .abs()
                .max((other.middle.y - middle.y).abs());
            away * 7 < wide * 32
        };
        if let Some(other) = self.finders[..self.found].iter_mut().find(same) {
            let mean = |all: i32, one: i32, seen: i32| (all * seen + one) / (seen + 1);
            other.middle.x = mean(other.middle.x, middle.x, other.seen);
            other.middle.y = mean(other.middle.y, middle.y, other.seen);
            other.width = mean(other.width, wide, other.seen);
            other.seen += 1;
            return Some(());
        }
        // If there is no space, one goes that is above this row and was seen on few rows for its width.
        let gone = |old: &Finder| old.seen * 12 < old.width && old.middle.y + 8 * old.width < y;
        let place = if self.found < FINDERS {
            self.found += 1;
            self.found - 1
        } else {
            self.finders.iter().position(gone)?
        };
        self.finders[place] = Finder {
            middle,
            width: wide,
            seen: 1,
        };
        Some(())
    }

    /// Notes the groups of three finders that look most like two sides of a square.
    fn group(&mut self) {
        for a in 0..self.found {
            for b in 0..self.found {
                for c in 0..b {
                    if let Some(corners) = self.corners(a, b, c) {
                        self.note(corners);
                    }
                }
            }
        }
    }

    fn corners(&self, a: usize, b: usize, c: usize) -> Option<Corners> {
        let [top, one, other] = [a, b, c].map(|i| self.finders[i]);
        if a == b || a == c || [top, one, other].iter().any(|finder| finder.seen < 2) {
            return None;
        }
        let (small, large) = (
            top.width.min(one.width).min(other.width),
            top.width.max(one.width).max(other.width),
        );
        let way = |to: Finder| {
            (
                i64::from(to.middle.x - top.middle.x),
                i64::from(to.middle.y - top.middle.y),
            )
        };
        let ((x1, y1), (x2, y2)) = (way(one), way(other));
        let (far1, far2) = (x1 * x1 + y1 * y1, x2 * x2 + y2 * y2);
        // The middles are 14 to 170 modules away from each other, and a module of a code that is turned looks
        // wider in a row, up to 1.4 times.
        let module = i64::from(top.width) * 16 / 7;
        let fits = |far: i64| far > (8 * module).pow(2) && far < (200 * module).pow(2);
        let slant = (x1 * x2 + y1 * y2).pow(2) / (far1 * far2 / 1024 + 1);
        let uneven = (far1 - far2).abs() * 1024 / (far1 + far2 + 1);
        if large * 2 > small * 3 + 4 || !fits(far1) || !fits(far2) || slant > 160 || uneven > 440 {
            return None;
        }
        let (right, below) = if x1 * y2 > y1 * x2 { (b, c) } else { (c, b) };
        Some(Corners {
            finders: [a, right, below],
            odd: slant + uneven + i64::from((large - small) * 512 / large),
        })
    }

    /// Keeps the best, in order.
    fn note(&mut self, corners: Corners) {
        let place = self.corners[..self.tries]
            .iter()
            .take_while(|other| other.odd <= corners.odd)
            .count();
        if place < TRIES {
            self.tries = (self.tries + 1).min(TRIES);
            self.corners[place..self.tries].rotate_right(1);
            self.corners[place] = corners;
        }
    }
}

/// The blocks from and up to which the limit of this block counts.
fn around(block: usize) -> (usize, usize) {
    (
        block.saturating_sub(AROUND),
        (block + AROUND + 1).min(BLOCKS),
    )
}
