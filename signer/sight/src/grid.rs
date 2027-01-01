//! Where the modules of a code are in the picture.

use crate::{Dots, Place, SIDE};

/// Parts of a module.
const EIGHTH: i32 = 8;
/// From a corner of the code to the middle of its finder.
const FINDER: i32 = 7 * EIGHTH / 2;

/// From places in a code to places in the picture, for a code that is seen from any side.
#[derive(Clone, Copy)]
struct Map {
    x: [i64; 3],
    y: [i64; 3],
    below: [i64; 3],
}

impl Map {
    /// The corners of a square with such a side, around from its origin.
    fn new(corners: [Place; 4], side: i32) -> Option<Self> {
        // Then the largest number below is 2^60. All corners of a code that is in the picture are nearer.
        let near = -0x2000..0x4000;
        if !corners
            .iter()
            .all(|corner| near.contains(&corner.x) && near.contains(&corner.y))
        {
            return None;
        }
        // Heckbert, Fundamentals of Texture Mapping and Image Warping, 1989, section 2.2.3, without its divisions.
        let [(x0, y0), (x1, y1), (x2, y2), (x3, y3)] =
            corners.map(|place| (i64::from(place.x), i64::from(place.y)));
        let (dx1, dx2, sx) = (x1 - x2, x3 - x2, x0 - x1 + x2 - x3);
        let (dy1, dy2, sy) = (y1 - y2, y3 - y2, y0 - y1 + y2 - y3);
        let whole = dx2 * dy1 - dx1 * dy2;
        let (g, h) = (dx2 * sy - sx * dy2, sx * dy1 - dx1 * sy);
        let side = i64::from(side);
        // A clockwise square has a positive one.
        (whole > 0).then_some(Map {
            x: [
                (x1 - x0) * whole + g * x1,
                (x3 - x0) * whole + h * x3,
                x0 * whole * side,
            ],
            y: [
                (y1 - y0) * whole + g * y1,
                (y3 - y0) * whole + h * y3,
                y0 * whole * side,
            ],
            below: [g, h, whole * side],
        })
    }

    fn at(&self, u: i32, v: i32) -> Option<Place> {
        let sum = |[a, b, c]: [i64; 3]| a * i64::from(u) + b * i64::from(v) + c;
        let below = sum(self.below);
        if below <= 0 {
            return None;
        }
        let coordinate = |row| i32::try_from(sum(row).div_euclid(below)).ok();
        Some(Place {
            x: coordinate(self.x)?,
            y: coordinate(self.y)?,
        })
    }
}

/// A code whose size is known.
pub(crate) struct Grid {
    corners: [Place; 4],
    map: Map,
    version: usize,
}

impl Grid {
    /// From the middles of the finders at the top left, the top right and the bottom left.
    pub(crate) fn find(
        dots: &Dots,
        [origin, right, below]: [Place; 3],
        go_on: &mut dyn FnMut() -> bool,
    ) -> Option<Self> {
        let across = modules(dots, origin, right)?;
        let down = modules(dots, origin, below)?;
        // Sixteenths of a module between the middles of two finders, which is 10 more than four times the version.
        let between = (across + down) / 2;
        let about = (between - 10 * 16 + 32) / 64;
        if !(0..=42).contains(&about) {
            return None;
        }
        let spot = (about > 1)
            .then(|| alignment(dots, [origin, right, below], between / 16, go_on))
            .flatten();
        let mut best: Option<(i32, Grid)> = None;
        // A module of a large code has three dots, so its size is not sure.
        let unsure = 2 + about / 8;
        for version in (about - unsure).max(1)..=(about + unsure).min(40) {
            let side = 10 + 4 * version;
            let (x, y) = (
                right.x + below.x - 2 * origin.x,
                right.y + below.y - 2 * origin.y,
            );
            let last = match spot {
                // The last alignment pattern is three modules before the middle of a finder that is not there.
                Some(spot) => Place {
                    x: spot.x + 3 * x / side,
                    y: spot.y + 3 * y / side,
                },
                None => Place {
                    x: origin.x + x,
                    y: origin.y + y,
                },
            };
            let corners = [origin, right, last, below];
            let Some(map) = Map::new(corners, side * EIGHTH) else {
                continue;
            };
            let grid = Grid {
                corners,
                map,
                version: version as usize,
            };
            let fits = grid.stripes(dots) * 1024 / (2 * (side - 7));
            if best.as_ref().is_none_or(|(other, _)| fits > *other) {
                best = Some((fits, grid));
            }
            if !go_on() {
                return None;
            }
        }
        // Of random dots, half would fit.
        best.filter(|(fits, _)| *fits > 400).map(|(_, grid)| grid)
    }

    pub(crate) fn version(&self) -> usize {
        self.version
    }

    pub(crate) fn size(&self) -> usize {
        17 + 4 * self.version
    }

    pub(crate) fn dark(&self, dots: &Dots, x: usize, y: usize) -> bool {
        self.part(dots, x as i32, y as i32, 4, 4)
    }

    fn part(&self, dots: &Dots, x: i32, y: i32, u: i32, v: i32) -> bool {
        let place = self
            .map
            .at(x * EIGHTH + u - FINDER, y * EIGHTH + v - FINDER);
        place.is_some_and(|place| dots.dark_at(place))
    }

    /// 1 if a module looks as it must, and -1 if not.
    fn fits(&self, dots: &Dots, x: i32, y: i32, dark: bool) -> i32 {
        if self.part(dots, x, y, 4, 4) == dark {
            1
        } else {
            -1
        }
    }

    /// The two lines between the finders, where every other module is dark.
    fn stripes(&self, dots: &Dots) -> i32 {
        let stripes = 8..self.size() as i32 - 8;
        stripes
            .map(|i| self.fits(dots, i, 6, i % 2 == 0) + self.fits(dots, 6, i, i % 2 == 0))
            .sum()
    }

    /// How well all fits that is the same in each code of this size, with three places in each module.
    fn fit(&self, dots: &Dots) -> i32 {
        let module = |x, y, dark| -> i32 {
            [(4, 4), (2, 2), (6, 6)]
                .map(|(u, v)| {
                    if self.part(dots, x, y, u, v) == dark {
                        1
                    } else {
                        -1
                    }
                })
                .iter()
                .sum()
        };
        let stripes = 8..self.size() as i32 - 8;
        let mut fit: i32 = stripes
            .map(|i| module(i, 6, i % 2 == 0) + module(6, i, i % 2 == 0))
            .sum();
        let far = self.size() as i32 - 4;
        for (cx, cy) in [(3, 3), (far, 3), (3, far)] {
            for i in 0..49 {
                let (dx, dy) = (i % 7 - 3, i / 7 - 3);
                fit += module(cx + dx, cy + dy, dx.abs().max(dy.abs()) != 2);
            }
        }
        let (places, count) = alignments(self.version);
        for &cy in &places[..count] {
            for &cx in &places[..count] {
                if !has_finder(&places[..count], cx, cy) {
                    for (i, dark) in ALIGNMENT.iter().enumerate() {
                        let (dx, dy) = (i as i32 % 5 - 2, i as i32 / 5 - 2);
                        fit += module(cx as i32 + dx, cy as i32 + dy, *dark);
                    }
                }
            }
        }
        fit
    }

    /// Moves the corners a little, for as long as more fits. False if nothing does.
    pub(crate) fn refine(&mut self, dots: &Dots, go_on: &mut dyn FnMut() -> bool) -> bool {
        let (mut best, mut better) = (self.fit(dots), false);
        let module = length(self.corners[0], self.corners[1]) / (self.size() as i32 - 7);
        for step in [module, module / 2, module / 4, module / 8] {
            for i in 0..16 {
                let mut corners = self.corners;
                let corner = &mut corners[(i / 4 + 2) % 4];
                let way = if i % 2 == 0 { step } else { -step };
                if i % 4 < 2 {
                    corner.x += way;
                } else {
                    corner.y += way;
                }
                let side = (self.size() as i32 - 7) * EIGHTH;
                if let Some(map) = Map::new(corners, side) {
                    let grid = Grid {
                        corners,
                        map,
                        ..*self
                    };
                    let fit = grid.fit(dots);
                    if fit > best {
                        (best, better) = (fit, true);
                        *self = grid;
                    }
                }
                if !go_on() {
                    return false;
                }
            }
        }
        better
    }
}

#[rustfmt::skip]
const ALIGNMENT: [bool; 25] = [
    true, true, true, true, true,
    true, false, false, false, true,
    true, false, true, false, true,
    true, false, false, false, true,
    true, true, true, true, true,
];

/// The rows, and columns, of the middles of the alignment patterns.
pub(crate) fn alignments(version: usize) -> ([usize; 7], usize) {
    let mut places = [6; 7];
    if version == 1 {
        return (places, 0);
    }
    let count = version / 7 + 2;
    let step = if version == 32 {
        26
    } else {
        (version * 4 + count * 2 + 1) / (count * 2 - 2) * 2
    };
    for (i, place) in places[1..count].iter_mut().rev().enumerate() {
        *place = 10 + 4 * version - i * step;
    }
    (places, count)
}

/// Three of the alignment patterns would lie on a finder, and so are not there.
pub(crate) fn has_finder(places: &[usize], x: usize, y: usize) -> bool {
    let last = places[places.len() - 1];
    (x, y) == (6, 6) || (x, y) == (6, last) || (x, y) == (last, 6)
}

/// Sixteenths of a module between the middles of two finders.
fn modules(dots: &Dots, a: Place, b: Place) -> Option<i32> {
    let far = length(a, b);
    // The width of each finder in this direction. If one side of it is unclear, the other counts twice.
    let width = |from: Place, to: Place| {
        let (x, y) = ((to.x - from.x) * 2048 / far, (to.y - from.y) * 2048 / far);
        match (edge(dots, from, x, y), edge(dots, from, -x, -y)) {
            (Some(one), Some(other)) => Some(one + other),
            (one, other) => one.or(other).map(|half| 2 * half),
        }
    };
    let both = width(a, b)? + width(b, a)?;
    Some(far * 16 * 14 / both)
}

/// How far the dark ring of a finder goes, in sixteenths of a dot. Each step is half a dot, in 1/4096.
fn edge(dots: &Dots, from: Place, x: i32, y: i32) -> Option<i32> {
    let mut changes = 0;
    // The largest module has 23 dots, for the smallest code.
    for i in 0..220 {
        let dark = dots.dark_at(Place {
            x: from.x + ((x * i) >> 8),
            y: from.y + ((y * i) >> 8),
        });
        if dark == (changes % 2 == 1) {
            changes += 1;
            if changes == 3 {
                return Some(i * 8 - 4);
            }
        }
    }
    None
}

fn length(a: Place, b: Place) -> i32 {
    let (x, y) = (i64::from(b.x - a.x), i64::from(b.y - a.y));
    ((x * x + y * y).isqrt() as i32).max(1)
}

/// The middle of the alignment pattern that is nearest to the fourth corner. `between` are the modules between two
/// finders.
fn alignment(
    dots: &Dots,
    [origin, right, below]: [Place; 3],
    between: i32,
    go_on: &mut dyn FnMut() -> bool,
) -> Option<Place> {
    let (right, below) = (
        (right.x - origin.x, right.y - origin.y),
        (below.x - origin.x, below.y - origin.y),
    );
    // Where it would be if the code were seen from straight ahead. Else it is up to so many dots away.
    let about =
        |from: i32, one: i32, other: i32| (from + (one + other) * (between - 3) / between) >> 4;
    let (x, y) = (
        about(origin.x, right.0, below.0),
        about(origin.y, right.1, below.1),
    );
    let far = (right.0.abs() + right.1.abs()).max(below.0.abs() + below.1.abs()) >> 4;
    let reach = far / 9 + 4 * far / between;
    let places: [(i32, i32); 25] = core::array::from_fn(|i| {
        let (u, v) = (i as i32 % 5 - 2, i as i32 / 5 - 2);
        let dot = |one: i32, other: i32| ((one * u + other * v) / between + 8) >> 4;
        (dot(right.0, below.0), dot(right.1, below.1))
    });
    // The best, and among equals the nearest. The middle is the mean of its equals next to it.
    let (mut best, mut near, mut sum, mut count) = (20, 0, (0, 0), 0);
    for dy in -reach..=reach {
        for dx in -reach..=reach {
            let (x, y) = (x + dx, y + dy);
            if !dots.dark(x, y) {
                continue;
            }
            let fits = places
                .iter()
                .zip(ALIGNMENT)
                .filter(|((u, v), dark)| dots.dark(x + u, y + v) == *dark)
                .count();
            let away = dx * dx + dy * dy;
            let next = count != 0
                && (sum.0 / count - x).abs().max((sum.1 / count - y).abs()) * between <= far;
            if fits > best || fits == best && !next && away < near {
                (best, near, sum, count) = (fits, away, (x, y), 1);
            } else if fits == best && next {
                (sum, count) = ((sum.0 + x, sum.1 + y), count + 1);
            }
        }
        if !go_on() {
            return None;
        }
    }
    let middle = |sum: i32| sum * 16 / count + 8;
    (count != 0).then(|| Place {
        x: middle(sum.0),
        y: middle(sum.1),
    })
}

const _: () = assert!(SIDE * 16 < 0x2000);
