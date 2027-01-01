//! Pictures of the Maix Cube's camera: codes from any side, torn, with any data, or only squares and dots.
//! Whatever is in a picture, the reader ends within a fixed number of steps, and it says nothing that is not there.

use crate::input::Input;
use oxivault_signer_sight::{Sight, LETTERS, SIDE};
use qrcodegen_no_heap::{QrCode, QrCodeEcc, Version};

/// The reader asks so often at most whether it shall go on. It feeds the watchdog each time.
const STEPS: usize = 6_000;

/// Squares on a paper, and the place of the paper in the picture.
struct Paper {
    size: i64,
    dark: Vec<bool>,
}

impl Paper {
    fn code(code: &QrCode) -> Self {
        let size = code.size();
        let dark = (0..size * size).map(|i| code.get_module(i % size, i / size));
        Paper {
            size: size.into(),
            dark: dark.collect(),
        }
    }

    /// The squares come from the input. With finders, so that the reader takes it for a code.
    fn squares(input: &mut Input) -> Self {
        let size = 17 + 4 * (1 + input.below(40));
        let bytes = input.bytes(size * size / 8);
        let bit = |i: usize| {
            bytes
                .get(i / 8 % bytes.len().max(1))
                .is_some_and(|b| b >> (i % 8) & 1 == 1)
        };
        let mut dark: Vec<bool> = (0..size * size).map(bit).collect();
        for (left, top) in [(0, 0), (size - 7, 0), (0, size - 7)] {
            for i in 0..49usize {
                let ring = (i % 7).abs_diff(3).max((i / 7).abs_diff(3));
                dark[(top + i / 7) * size + left + i % 7] = ring != 2;
            }
        }
        Paper {
            size: size as i64,
            dark,
        }
    }

    /// Paints the paper over what is there. Each dot looks where its ray meets it, in 1/65536 of a square.
    fn paint(&self, dots: &mut [u8], input: &mut Input) {
        let scale = 65536 * self.size / (120 + 2 * i64::from(input.byte()));
        let [turn, lean_x, lean_y] = [(); 3].map(|()| i64::from(input.byte() as i8));
        let (x0, y0) = (i64::from(input.byte()) + 112, i64::from(input.byte()) + 112);
        // The light paper is a little wider than its squares.
        let border = 2;
        for (i, dot) in dots.iter_mut().enumerate() {
            let (x, y) = ((i % SIDE) as i64 - x0, (i / SIDE) as i64 - y0);
            // From 1/2 to 3/2 of the distance.
            let far = (4096 + (x * lean_x + y * lean_y) / 32).clamp(2048, 6144);
            let square =
                |a: i64| (a * scale * far / 4096 + 65536 * self.size / 2).div_euclid(65536);
            let (u, v) = (square(x + y * turn / 64), square(y - x * turn / 64));
            let inside = 0..self.size;
            if inside.contains(&u) && inside.contains(&v) {
                *dot = if self.dark[(v * self.size + u) as usize] {
                    40
                } else {
                    210
                };
            } else if (-border..self.size + border).contains(&u)
                && (-border..self.size + border).contains(&v)
            {
                *dot = 210;
            }
        }
    }
}

/// What the reader says about a picture, looking at it in both of its ways.
fn read(sight: &mut Sight, dots: &[u8]) -> Vec<Option<Vec<u8>>> {
    let mut texts = vec![];
    for _ in 0..2 {
        let mut steps = 0;
        let mut go_on = || {
            steps += 1;
            assert!(steps <= STEPS, "the work has no end");
            true
        };
        assert!(sight.look(
            &mut |y, row| row.copy_from_slice(&dots[y * SIDE..][..SIDE]),
            &mut go_on
        ));
        while let Some(found) = sight.next(&mut go_on) {
            let text = found.is_ok().then(|| sight.text().to_vec());
            assert!(text
                .as_ref()
                .is_none_or(|text| (1..=LETTERS).contains(&text.len())));
            texts.push(text);
        }
    }
    texts
}

pub fn run(bytes: &[u8]) {
    let mut input = Input::new(bytes);
    let mut dots = vec![200; SIDE * SIDE];
    // What an honest reader may say, if the picture has nothing but codes that are known.
    let mut known = Some(vec![]);
    for _ in 0..1 + input.below(3) {
        let kind = input.below(4);
        let level = [
            QrCodeEcc::Low,
            QrCodeEcc::Medium,
            QrCodeEcc::Quartile,
            QrCodeEcc::High,
        ][input.below(4)];
        let version = Version::new(1 + input.below(40) as u8);
        let (mut one, mut two) = ([0; 4000], [0; 4000]);
        match kind {
            0 | 1 => {
                let count = input.below(200);
                let text = input.bytes(count).to_vec();
                one[..text.len()].copy_from_slice(&text);
                let code = QrCode::encode_binary(
                    &mut one,
                    text.len(),
                    &mut two,
                    level,
                    version,
                    Version::MAX,
                    None,
                    false,
                );
                let Ok(code) = code else { continue };
                Paper::code(&code).paint(&mut dots, &mut input);
                // A code without a letter is a strange one.
                known
                    .iter_mut()
                    .for_each(|known| known.push((!text.is_empty()).then(|| text.clone())));
            }
            2 => {
                // Any data, which the bytes behind it correct.
                let count = QrCode::encode_segments_to_codewords(
                    &[],
                    &mut one,
                    level,
                    version,
                    version,
                    false,
                )
                .unwrap()
                .0;
                let data = input.bytes(count);
                one[..data.len()].copy_from_slice(data);
                Paper::code(&QrCode::encode_codewords(
                    &mut one, count, &mut two, level, version, None,
                ))
                .paint(&mut dots, &mut input);
                known = None;
            }
            _ => {
                Paper::squares(&mut input).paint(&mut dots, &mut input);
                known = None;
            }
        }
    }
    // Spots, and then noise.
    for _ in 0..input.below(8) {
        let [x, y, wide, high, light] = input.array().map(usize::from);
        for y in (2 * y..SIDE).take(high / 4) {
            dots[y * SIDE..][(2 * x).min(SIDE)..SIDE]
                .iter_mut()
                .take(wide / 4)
                .for_each(|dot| *dot = light as u8);
        }
    }
    let (noise, mut seed) = (u32::from(input.byte() / 2), 1 + u32::from(input.byte()));
    for dot in &mut dots {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        *dot = dot.saturating_add((seed % (noise + 1)) as u8);
    }

    let mut sight = Box::new(Sight::new());
    let texts = read(&mut sight, &dots);
    if let Some(known) = known {
        for text in &texts {
            assert!(known.contains(text), "a text that is in no code");
        }
    }
    // The next picture is another one, and nothing of this one is left.
    assert!(
        read(&mut sight, &vec![200; SIDE * SIDE]).is_empty(),
        "a code in an empty picture"
    );
    // It can stop at any step, and then does nothing more.
    let (before, mut asked) = (usize::from(input.half() % 4096), 0);
    let mut go_on = || {
        asked += 1;
        assert!(asked <= before + 1, "it goes on after the end");
        asked <= before
    };
    if sight.look(
        &mut |y, row| row.copy_from_slice(&dots[y * SIDE..][..SIDE]),
        &mut go_on,
    ) {
        while sight.next(&mut go_on).is_some() {}
    }
}
