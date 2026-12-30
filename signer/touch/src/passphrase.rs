//! Typing the passphrase: every printable ASCII character, on four pages of keys. It is shown, because a
//! mistake would open another wallet.

use crate::face::Touch;
use crate::paint::*;
use crate::words::ALPHABET;
use crate::Glass;
use oxivault_signer_screen::{decimal, Device, Line, Off, Passphrase, Secret};

const COLUMNS: usize = 6;
const KEY: usize = 60;
const KEYS: usize = 276;
const SHOWN: usize = 64;
/// A row of the text.
const ROW: usize = 34;
const LETTERS: usize = 29;

const LAYERS: [(&[u8], &[u8]); 4] = [
    (b"abc", ALPHABET),
    (b"ABC", b"ABCDEFGHIJKLMNOPQRSTUVWXYZ"),
    (b"123", b"1234567890.,:;!?'\"-+*/=()@#$&%"),
    (b"{|}", b"<>[]{}\\|^~`_"),
];

impl<G: Glass + Device> Touch<'_, G> {
    pub(crate) fn passphrase(
        &mut self,
        text: &mut Secret<Passphrase>,
        approval_name: bool,
    ) -> Result<bool, Off> {
        let mut layer = 0;
        self.page(
            if approval_name {
                b"Approval name"
            } else {
                b"Passphrase"
            },
            false,
        );
        self.show_typed(text, approval_name);
        loop {
            let (_, signs) = LAYERS[layer];
            let mut buttons = Buttons::new();
            for (i, sign) in signs.chunks(1).enumerate() {
                let y = KEYS + i / COLUMNS * (KEY + GAP);
                buttons.add(
                    Area::beside(i % COLUMNS, COLUMNS, y, KEY),
                    sign,
                    Look::Plain,
                );
            }
            for (i, (name, _)) in LAYERS.iter().enumerate() {
                let look = if i == layer { Look::Off } else { Look::Plain };
                buttons.add(Area::beside(i, 4, LAST - HIGH - GAP, HIGH), name, look);
            }
            let labels: [&[u8]; 4] = [b"Cancel", b"Space", b"Delete", b"Go on"];
            for (i, label) in labels.into_iter().enumerate() {
                let look = if i == 3 { Look::Main } else { Look::Plain };
                buttons.add(Area::beside(i, 4, LAST, HIGH), label, look);
            }
            self.glass.fill(
                Area::new(0, KEYS, WIDTH, LAST - HIGH - 2 * GAP - KEYS),
                BLACK,
            );
            buttons.draw(self.glass);
            // The keys stay as they are until the user wants others.
            layer = loop {
                let picked = self.pick(&buttons)?;
                match picked.checked_sub(signs.len()) {
                    None if !approval_name || text.0.as_bytes().len() < 20 => {
                        text.0.push(signs[picked]);
                    }
                    Some(layer @ 0..4) => break layer,
                    Some(4) => return Ok(false),
                    Some(5) if !approval_name || text.0.as_bytes().len() < 20 => {
                        text.0.push(b' ');
                    }
                    Some(6) => {
                        text.0.pop();
                    }
                    Some(7) if !approval_name || !text.0.as_bytes().is_empty() => return Ok(true),
                    _ => {}
                }
                self.show_typed(text, approval_name);
            };
        }
    }

    fn show_typed(&mut self, text: &Secret<Passphrase>, approval_name: bool) {
        let typed = text.0.as_bytes();
        self.glass
            .fill(Area::new(0, SHOWN - 4, WIDTH, KEYS - SHOWN), BLACK);
        for (i, row) in typed.chunks(LETTERS).enumerate() {
            let y = SHOWN + i * ROW;
            SMALL.write(self.glass, EDGE, y, row, WHITE);
            // A space is an open box, or nobody could see it at the end or count them.
            for (j, _) in row.iter().enumerate().filter(|(_, b)| **b == b' ') {
                let x = EDGE + j * SMALL.step + 1;
                self.glass.fill(Area::new(x, y + 20, 2, 7), AMBER);
                self.glass.fill(Area::new(x + 11, y + 20, 2, 7), AMBER);
                self.glass.fill(Area::new(x, y + 27, 13, 2), AMBER);
            }
        }
        let count = decimal(typed.len() as u32);
        let characters: &[u8] = if text.0.is_full() || approval_name && typed.len() == 20 {
            b" characters (full)"
        } else if typed.len() == 1 {
            b" character"
        } else {
            b" characters"
        };
        let line = Line::<31>::of(&[count.as_bytes(), characters]).unwrap_or_default();
        let line = if approval_name && typed.is_empty() {
            &b"Type 1 to 20 characters."[..]
        } else if typed.is_empty() {
            &b"If there is none, go on."[..]
        } else {
            line.as_bytes()
        };
        SMALL.write(self.glass, EDGE, SHOWN + 5 * ROW + 2, line, SILVER);
    }
}
