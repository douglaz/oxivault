//! Reads the official firmware's screens. Its letters are known by a digest of their shape, so none
//! of its font is kept here: a line of `letters.txt` is a digest and what the shape says.

use std::collections::HashMap;
use wltemu::drive::glyph::{segment, Bitmap, GlyphBox, Line};
use wltemu::drive::png;
use wltemu::drive::{region_hash, Rect};
use wltemu::wallet::Frame;

const LETTERS: &str = include_str!("../letters.txt");

/// Recognize fixed lines on the pinned stock Mk4 release and its boot program. The strip ends
/// before the scroll bar and excludes the PIN entry, challenge words and other changing pixels.
pub fn mk4_stock(frame: Frame<'_>) -> String {
    const LINES: &[(&str, u16, u16, u64)] = &[
        ("Enter PIN Prefix", 0, 16, 0x728b_cc73_b94c_9ac4),
        ("Recognize these", 0, 16, 0xd6cc_25d3_cfd5_d3f1),
        ("Enter rest of PIN", 0, 16, 0xfbd7_2785_7d35_85b5),
        ("Import Existing", 30, 14, 0xbdb1_2996_3823_638b),
        ("Upgrade Firmware", 30, 14, 0x309f_9587_3756_6adf),
        ("From MicroSD", 16, 12, 0x5474_a25e_5543_f1f4),
        ("trial.dfu", 2, 13, 0xe990_434f_dfbb_328d),
        ("WARNING", 2, 15, 0xe301_b4f8_e4f6_9351),
        ("Insert Card", 40, 16, 0xe8be_cd52_f544_3edf),
    ];
    LINES
        .iter()
        .filter_map(|&(name, y, h, expected)| {
            let strip = Rect { x: 0, y, w: 118, h };
            (region_hash(&frame, strip) == expected).then_some(name)
        })
        .collect::<Vec<_>>()
        .join("\n")
}

pub struct Reader {
    letters: HashMap<u64, String>,
}

/// FNV-1a over the shape of a glyph and its height above the line.
fn digest(glyph: &GlyphBox) -> u64 {
    glyph.key().iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x100_0000_01b3)
    })
}

/// A gap this wide between two glyphs is a space.
const SPACE: usize = 5;

impl Reader {
    pub fn new() -> Self {
        let letters = LETTERS
            .lines()
            .filter_map(|l| l.split_once(' '))
            .filter_map(|(d, s)| Some((u64::from_str_radix(d, 16).ok()?, s.to_string())))
            .collect();
        Self { letters }
    }

    fn line(&self, line: &Line) -> String {
        let mut out = String::new();
        let mut end = None;
        for g in &line.glyphs {
            if end.is_some_and(|e| g.x >= e + SPACE) {
                out.push(' ');
            }
            out.push_str(
                self.letters
                    .get(&digest(g))
                    .map_or("\u{fffd}", String::as_str),
            );
            end = Some(g.x + g.bitmap.width);
        }
        out
    }

    /// The lines of a picture. Every band of text is read against its own background, because the
    /// chosen line of a menu is dark on light.
    pub fn read(&self, bitmap: &Bitmap) -> Vec<String> {
        segment(bitmap).iter().map(|l| self.line(l)).collect()
    }
}

/// Learn letters: the band of a stored picture says `text`. Prints lines for `letters.txt`.
pub fn learn(file: &str, x: usize, y: usize, w: usize, h: usize, text: &str) {
    let p = png::decode(&std::fs::read(file).expect("picture")).expect("a PNG");
    let bitmap = Bitmap::from_rgba_region(p.width as usize, p.height as usize, &p.rgba, x, y, w, h);
    let lines = segment(&bitmap);
    if text.is_empty() {
        for row in bitmap.rows() {
            println!("{row}");
        }
    }
    let glyphs: Vec<&GlyphBox> = lines.iter().flat_map(|l| &l.glyphs).collect();
    let wanted: Vec<char> = text.chars().filter(|c| !c.is_whitespace()).collect();
    if glyphs.len() != wanted.len() {
        eprintln!("{} glyphs, {} letters", glyphs.len(), wanted.len());
        for l in &lines {
            for g in &l.glyphs {
                eprintln!(
                    "x {} y {} w {} h {}",
                    g.x, g.y, g.bitmap.width, g.bitmap.height
                );
            }
        }
        return;
    }
    for (g, c) in glyphs.iter().zip(wanted) {
        println!("{:016x} {c}", digest(g));
    }
}
