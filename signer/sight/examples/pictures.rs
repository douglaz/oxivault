//! Draws codes as a camera sees them. `pictures` counts how many of them are read, each drawn from its number only.
//! `pictures FOLDER` also writes them there, for another reader. `pictures show FILE TURNED TILTED BLUR` takes a text
//! from the standard input, and writes what the camera of the Maix Cube would see of its code: 640 x 480 dots in RGB.
//! Without a text the code has only the name of a set of letters, which the reader does not take.

use oxivault_signer_sight::{Sight, SIDE};
use qrcodegen_no_heap::{Mask, QrCode, QrCodeEcc, QrSegment, Version};
use std::io::Write;

/// Numbers that look random (Marsaglia, Xorshift RNGs, 2003).
struct Dice(u64);

impl Dice {
    /// Between -1 and 1.
    fn roll(&mut self) -> f64 {
        for (left, by) in [(true, 13), (false, 7), (true, 17)] {
            self.0 ^= if left { self.0 << by } else { self.0 >> by };
        }
        (self.0 >> 12) as f64 / (1u64 << 51) as f64 - 1.0
    }

    fn below(&mut self, limit: usize) -> usize {
        ((self.roll() + 1.0) / 2.0 * limit as f64) as usize % limit
    }
}

/// How a picture is taken. Lengths are parts of a side of the picture.
#[derive(Clone, Copy)]
struct Look {
    version: u8,
    level: QrCodeEcc,
    /// The code without its border.
    size: f64,
    /// In degrees.
    turned: f64,
    tilted: f64,
    /// The width of the blur, in dots.
    blur: f64,
    light: f64,
    dark: f64,
    noise: f64,
    /// How much darker one side of the picture is.
    shade: f64,
    shift: (f64, f64),
}

const PLAIN: Look = Look {
    version: 13,
    level: QrCodeEcc::Low,
    size: 0.8,
    turned: 0.0,
    tilted: 0.0,
    blur: 0.5,
    light: 220.0,
    dark: 30.0,
    noise: 3.0,
    shade: 0.0,
    shift: (0.0, 0.0),
};

struct Code {
    text: String,
    size: i32,
    dark: Vec<bool>,
}

fn code(look: &Look, dice: &mut Dice) -> Code {
    // Most of what such a code holds.
    let version = Version::new(look.version);
    let (mut text, mut made) = (String::new(), None);
    let mut letters = look.version as usize * look.version as usize * 4 + 30;
    while made.is_none() {
        letters = letters * 9 / 10;
        text = (0..letters)
            .map(|_| b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[dice.below(36)] as char)
            .collect();
        let (mut scratch, mut memory) = (vec![0; 4000], vec![0; 4000]);
        let mask = Some(Mask::new(dice.below(8) as u8));
        let code = QrCode::encode_text(
            &text,
            &mut scratch,
            &mut memory,
            look.level,
            version,
            version,
            mask,
            false,
        );
        made = code.ok().map(|code| {
            let size = code.size();
            (
                size,
                (0..size * size)
                    .map(|i| code.get_module(i % size, i / size))
                    .collect(),
            )
        });
    }
    let (size, dark) = made.unwrap();
    Code { text, size, dark }
}

/// How dark the paper is at each dot, from 0 to 1. A camera looks at the middle, from two widths away.
fn draw(paper: &mut [f64], look: &Look, code: &Code) {
    const FINE: usize = 3;
    let (sin, cos) = look.turned.to_radians().sin_cos();
    let (slope_sin, slope_cos) = look.tilted.to_radians().sin_cos();
    let module = look.size / f64::from(code.size);
    for (i, dot) in paper.iter_mut().enumerate() {
        for fine in 0..FINE * FINE {
            let part = |i: usize, fine: usize| {
                (i as f64 + (fine as f64 + 0.5) / FINE as f64) / SIDE as f64 - 0.5
            };
            let x = part(i % SIDE, fine % FINE) - look.shift.0;
            let y = part(i / SIDE, fine / FINE) - look.shift.1;
            // Where the ray through this dot meets a paper that leans back.
            let far = 2.0 / (slope_cos * 2.0 - y * slope_sin) * 2.0;
            let (px, py) = (x * far / 2.0, y * far / 2.0);
            let (u, v) = (
                (px * cos + py * sin) / module,
                (py * cos - px * sin) / module,
            );
            let (u, v) = (
                u + f64::from(code.size) / 2.0,
                v + f64::from(code.size) / 2.0,
            );
            let inside = 0.0..f64::from(code.size);
            if inside.contains(&u)
                && inside.contains(&v)
                && code.dark[(v as i32 * code.size + u as i32) as usize]
            {
                *dot += 1.0 / (FINE * FINE) as f64;
            }
        }
    }
}

fn blurred(paper: &[f64], blur: f64) -> Vec<f64> {
    let reach = (blur * 3.0).ceil() as i32;
    let weights: Vec<f64> = (-reach..=reach)
        .map(|i| (-f64::from(i * i) / (2.0 * blur * blur)).exp())
        .collect();
    let all: f64 = weights.iter().sum();
    let pass = |from: &[f64], (dx, dy): (i32, i32)| -> Vec<f64> {
        let last = SIDE as i32 - 1;
        let dot =
            |x: i32, y: i32| from[y.clamp(0, last) as usize * SIDE + x.clamp(0, last) as usize];
        let place = |i: usize| ((i % SIDE) as i32, (i / SIDE) as i32);
        let mixed = |i| {
            let (x, y) = place(i);
            (-reach..=reach)
                .zip(&weights)
                .map(|(k, weight)| dot(x + k * dx, y + k * dy) * weight)
                .sum::<f64>()
                / all
        };
        (0..SIDE * SIDE).map(mixed).collect()
    };
    pass(&pass(paper, (1, 0)), (0, 1))
}

fn taken(paper: &[f64], look: &Look, dice: &mut Dice) -> Vec<u8> {
    let dots = blurred(paper, look.blur);
    let light = |(i, dot): (usize, &f64)| {
        let shade = 1.0 - look.shade * (i % SIDE) as f64 / SIDE as f64;
        let noise = (dice.roll() + dice.roll() + dice.roll()) * look.noise;
        ((look.light - (look.light - look.dark) * dot) * shade + noise).clamp(0.0, 255.0) as u8
    };
    dots.iter().enumerate().map(light).collect()
}

/// All texts in the picture. The reader has two ways, and takes the other for the next picture after one that
/// showed it nothing. A camera soon has the next.
fn read(sight: &mut Sight, picture: &[u8]) -> Vec<String> {
    let mut texts = Vec::new();
    for _ in 0..2 {
        assert!(sight.look(
            &mut |y, row| row.copy_from_slice(&picture[y * SIDE..][..SIDE]),
            &mut || true
        ));
        while let Some(Ok(())) = sight.next(&mut || true) {
            texts.push(String::from_utf8_lossy(sight.text()).into_owned());
        }
        if !texts.is_empty() {
            break;
        }
    }
    texts
}

fn show(file: &str, numbers: &[f64]) {
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let (mut scratch, mut memory) = (vec![0; 4000], vec![0; 4000]);
    let (least, most, level) = (Version::MIN, Version::MAX, QrCodeEcc::Low);
    let mut bits = [0; 2];
    let code = if text.is_empty() {
        let names = [QrSegment::make_eci(26, &mut bits)];
        let (length, level, version) =
            QrCode::encode_segments_to_codewords(&names, &mut memory, level, least, most, false)
                .unwrap();
        QrCode::encode_codewords(&mut memory, length, &mut scratch, level, version, None)
    } else {
        QrCode::encode_text(
            &text,
            &mut scratch,
            &mut memory,
            level,
            least,
            most,
            None,
            false,
        )
        .unwrap()
    };
    let size = code.size();
    let dark = (0..size * size)
        .map(|i| code.get_module(i % size, i / size))
        .collect();
    let look = Look {
        size: 0.7,
        turned: numbers[0],
        tilted: numbers[1],
        blur: numbers[2],
        ..PLAIN
    };
    let mut paper = vec![0.0; SIDE * SIDE];
    draw(&mut paper, &look, &Code { text, size, dark });
    let picture = taken(&paper, &look, &mut Dice(1));
    let mut wide = vec![look.light as u8; 640 * SIDE];
    for (row, dots) in wide.chunks_mut(640).zip(picture.chunks(SIDE)) {
        row[80..][..SIDE].copy_from_slice(dots);
    }
    std::fs::write(
        file,
        wide.iter().flat_map(|&dot| [dot; 3]).collect::<Vec<_>>(),
    )
    .unwrap();
}

fn main() {
    let words: Vec<String> = std::env::args().skip(1).collect();
    if let [show_it, file, numbers @ ..] = &words[..] {
        assert!(show_it == "show" && numbers.len() == 3);
        return show(
            file,
            &numbers
                .iter()
                .map(|number| number.parse().unwrap())
                .collect::<Vec<_>>(),
        );
    }
    let folder = words.first();
    // What a person does who holds the device well, then one trouble at a time, and what is no whole code.
    type Trouble = (&'static str, fn(&mut Look, &mut Dice));
    let troubles: [Trouble; 12] = [
        ("held well", |look, dice| {
            (look.turned, look.tilted, look.blur) = (dice.roll() * 8.0, dice.roll() * 8.0, 0.6);
        }),
        ("turned", |look, dice| {
            (look.size, look.turned) = (0.66, dice.roll() * 180.0)
        }),
        ("tilted", |look, dice| {
            (look.size, look.turned) = (0.66, dice.roll() * 180.0);
            look.tilted = 20.0 + dice.roll() * 10.0;
        }),
        ("blurred", |look, _| look.blur = 1.2),
        ("dim", |look, _| {
            (look.light, look.dark, look.noise) = (50.0, 20.0, 2.0)
        }),
        ("noisy", |look, _| look.noise = 20.0),
        ("shaded", |look, _| look.shade = 0.8),
        ("small", |look, _| look.size *= 0.7),
        ("aside", |look, dice| {
            look.size = 0.6;
            look.shift = (dice.roll() * 0.17, dice.roll() * 0.17);
        }),
        ("two", |look, _| {
            (look.size, look.shift) = (0.44, (-0.24, -0.24))
        }),
        ("cut", |look, _| look.shift = (0.3, 0.0)),
        ("no code", |_, _| {}),
    ];
    let sizes = [1, 2, 4, 7, 10, 13, 17, 20, 23, 27, 30, 35, 40];
    let one = |row: usize, version: u8, round: usize| {
        let (name, change) = troubles[row];
        let number = 1 + row * 10_000 + version as usize * 100 + round;
        let mut dice = Dice((number as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let level = [
            QrCodeEcc::Low,
            QrCodeEcc::Medium,
            QrCodeEcc::Quartile,
            QrCodeEcc::High,
        ][round % 4];
        let mut look = Look {
            version,
            level,
            ..PLAIN
        };
        change(&mut look, &mut dice);
        let mut shown = code(&look, &mut dice);
        let mut paper = vec![0.0; SIDE * SIDE];
        let mut texts = vec![];
        if name == "no code" {
            // Squares as in the codes of another kind, without the three that stand in the corners.
            shown.dark.fill_with(|| dice.below(2) == 0);
        } else if name != "cut" {
            texts.push(shown.text.clone());
        }
        draw(&mut paper, &look, &shown);
        if name == "two" {
            look.shift = (0.24, 0.24);
            let other = code(&look, &mut dice);
            draw(&mut paper, &look, &other);
            texts.push(other.text);
        }
        texts.sort();
        let picture = taken(&paper, &look, &mut dice);
        if let Some(folder) = &folder {
            let name = format!("{folder}/{row}-{version}-{round}");
            let mut file = std::fs::File::create(format!("{name}.pgm")).unwrap();
            write!(file, "P5\n{SIDE} {SIDE}\n255\n").unwrap();
            file.write_all(&picture).unwrap();
            std::fs::write(format!("{name}.txt"), texts.join("\n")).unwrap();
        }
        let mut seen = read(&mut Box::new(Sight::new()), &picture);
        seen.sort();
        seen == texts
    };
    let line = |row: usize| {
        let good = |version| (0..8).filter(|&round| one(row, version, round)).count();
        sizes.map(good)
    };
    let rows: Vec<_> = std::thread::scope(|scope| {
        let all: Vec<_> = (0..troubles.len())
            .map(|row| scope.spawn(move || line(row)))
            .collect();
        all.into_iter().map(|row| row.join().unwrap()).collect()
    });
    let text = |numbers: &[u8]| numbers.iter().map(|n| format!("{n:4}")).collect::<String>();
    println!("{:10}{}", "version", text(&sizes));
    for ((name, _), good) in troubles.iter().zip(&rows) {
        println!("{name:10}{}", text(&good.map(|good| good as u8)));
    }
    // Sparrow's largest codes and our own are no larger than version 27, the tenth here.
    let good: usize = rows.iter().flat_map(|row| &row[..10]).sum();
    let all = troubles.len() * 10 * 8;
    println!("{good} of {all} up to version 27");
    assert!(good * 100 >= all * 97, "Too few");
}
