//! Reads the Mk4 display captured by the emulator.

use crate::bench::Bench;
use crate::common::WORDS;
use oxivault_signer_screen::oled::{HEIGHT, WIDTH};
use oxivault_signer_simulator::{read_oled, Seen};
use rsemu_core::state::{ChunkReader, Source, StateReader};
use wltemu::wallet::{state::Reader, Frame, Wallet};

/// Read the bytes held by the controller even when its pixels are switched off.
pub fn ram(wallet: &dyn Wallet) -> [u8; WIDTH * HEIGHT / 8] {
    let board = wallet.save_board().expect("the Mk4 board snapshot");
    let mut fields = Reader::new(&board);
    assert_eq!(fields.str().unwrap(), "coldcard/1");
    let machine = StateReader::new(fields.bytes().unwrap()).expect("the machine snapshot");
    let (class, version, bytes) = machine.load_raw("oled").expect("the OLED snapshot");
    assert_eq!((class, version), ("solomon.ssd1306", 2));
    ChunkReader::new(bytes)
        .read_bytes()
        .unwrap()
        .try_into()
        .expect("eight banks of controller RAM")
}

pub fn read_ram(wallet: &dyn Wallet) -> Option<Seen> {
    let raw = ram(wallet);
    read_oled(|x, y| ink(&raw, x, y))
}

fn ink(raw: &[u8], x: usize, y: usize) -> bool {
    raw[y / 8 * WIDTH + x] & (1 << (y % 8)) != 0
}

pub fn nothing_secret(b: &Bench, when: &str) {
    let raw = ram(b.d.wallet());
    let frame = b.d.frame();
    assert_eq!(
        (usize::from(frame.width), usize::from(frame.height)),
        (WIDTH, HEIGHT)
    );
    for (i, pixel) in frame.rgba.as_chunks::<4>().0.iter().enumerate() {
        assert_eq!(
            ink(&raw, i % WIDTH, i / WIDTH),
            pixel[0] >= 128,
            "{when}: hidden OLED ink"
        );
    }
    if let Some(page) = read_oled(|x, y| ink(&raw, x, y)) {
        let secret = page
            .rows
            .iter()
            .flat_map(|row| row.split_whitespace())
            .any(|cell| cell == "TREZOR" || WORDS.split_whitespace().any(|word| cell == word));
        assert!(
            !secret,
            "{when}: the OLED retains a seed word or passphrase"
        );
    }
}

pub fn read(frame: Frame<'_>) -> Option<Seen> {
    if usize::from(frame.width) != WIDTH || usize::from(frame.height) != HEIGHT {
        return None;
    }
    read_oled(|x, y| frame.rgba[(WIDTH * y + x) * 4] >= 128)
}
