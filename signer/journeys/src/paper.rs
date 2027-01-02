//! Seed words as a QR code on paper: drawn from the display, read again, and used for the check of a backup.

use crate::bench::Bench;
use crate::common::WORDS;
use crate::mk4;
use crate::roads::Files;
use crate::signer::{menu, nothing_secret, secrets_in, something_secret, switched_off, NOWHERE};
use bip39::Mnemonic;
use oxivault_signer_core::Model;
use oxivault_signer_simulator::CODE_PART;
use std::process::Command;

/// The text of a code of these words, by the specification of SeedQR.
pub fn digits(words: &Mnemonic) -> String {
    words.word_indices().map(|i| format!("{i:04}")).collect()
}

/// Draws all parts of the code on paper, from the question about it to the page for the passphrase. ZBar reads the
/// paper, and a device with a scanner too. `on_last` gets the bits of the code while its last part is shown.
pub fn draw(b: &mut Bench, words: &Mnemonic, on_last: impl FnOnce(&mut Bench, &[u8])) {
    b.wait("Draw them as a code?", 10);
    menu(b, "Draw it on paper");
    b.wait("Keep this private", 10);
    b.press("enter");
    let (across, side) = if words.word_count() == 12 {
        (5, 25)
    } else {
        (6, 29)
    };
    let mut squares = vec![None; side * side];
    for part in 0..across * across {
        let (down, right) = (part / across, part % across);
        let letter = char::from(b'A' + down as u8);
        let (place, number, all) = (right + 1, part + 1, across * across);
        let title = format!("{CODE_PART}{letter}{place}, {number} of {all}");
        b.wait_for(&title, 10, |b| b.ours().is_some_and(|s| s.title == title));
        for (y, row) in b.ours().unwrap().rows.iter().enumerate() {
            for (x, square) in row.bytes().enumerate() {
                squares[(5 * down + y) * side + 5 * right + x] = Some(square == b'#');
            }
        }
        if part == 0 {
            b.picture("first-part");
        }
        if number < all {
            b.press("enter");
        }
    }
    let squares: Option<Vec<bool>> = squares.into_iter().collect();
    let squares = squares.expect("every square of the code");
    // The signer has a bit for each square, the first one in the lowest place.
    let bits = squares.chunks(8).map(|eight| {
        let bits = eight.iter().enumerate();
        bits.map(|(i, black)| u8::from(*black) << i).sum()
    });
    on_last(b, &bits.collect::<Vec<u8>>());
    b.press("enter");

    const DOT: usize = 8;
    let wide = (side + 8) * DOT;
    let mut paper = format!("P5\n{wide} {wide}\n255\n").into_bytes();
    paper.extend((0..wide * wide).map(|at| {
        let [x, y] = [at % wide, at / wide].map(|n| (n / DOT).wrapping_sub(4));
        let black = x < side && y < side && squares[y * side + x];
        if black {
            0
        } else {
            255
        }
    }));
    b.keep("paper.pgm", &paper);
    let read = Command::new("zbarimg")
        .args(["--quiet", "--raw", "-Sdisable", "-Sqrcode.enable"])
        .arg(b.out().join("paper.pgm"))
        .output()
        .expect("ZBar");
    let text = String::from_utf8(read.stdout).expect("a text");
    assert_eq!(text.trim_end(), digits(words), "the drawing");
    println!("ZBar reads the drawn code of {} words", words.word_count());
    if matches!(b.model, Model::Q) {
        b.wait("Is the drawing right?", 10);
        menu(b, "Scan the drawing");
        scan(b, text.trim_end().as_bytes());
        b.wait("The drawing is right", 10);
        b.press("enter");
    } else {
        b.wait("Not checked yet", 10);
        b.press("enter");
        b.wait("Is the drawing right?", 10);
        menu(b, "Go on");
    }
}

fn scan(b: &mut Bench, text: &[u8]) {
    b.wait("Hold the code to", 30);
    b.scanner().show(text);
}

/// Every end that comes without a key of the user, each from the page that is shown now.
pub fn ends(b: &mut Bench, place: &str, gone: impl Fn(&Bench, &str)) {
    let here = b.d.save_state().expect("a checkpoint");
    for end in ["five quiet minutes", "a power cut", "a crash"] {
        match end {
            "five quiet minutes" if matches!(b.model, Model::Mk4) => mk4::wait_for_lock(b),
            "five quiet minutes" => b.wait("Locked", 310),
            "a power cut" => {
                b.d.wallet_mut().power_cycle().expect("off and on");
                b.wait("For test coins only", 60);
            }
            _ => {
                b.goto(NOWHERE);
                b.wait("stopped by a mistake", 60);
            }
        }
        gone(b, &format!("{place}, after {end}"));
        b.d.load_state(&here).expect("restore the checkpoint");
    }
}

/// Words from a code, and the check of a backup: what is left of them after each way out.
pub fn exits(b: &mut Bench, files: &Files) {
    let words = Mnemonic::parse(WORDS).unwrap();
    let holds = |b: &Bench, what| assert!(secrets_in(b).iter().any(|hit| hit.contains(what)));
    if matches!(b.model, Model::Q) {
        b.load(&files.state("signer"));
        b.press("enter");
        b.wait("Scan the words", 10);
        menu(b, "Scan the words");
        scan(b, digits(&words).as_bytes());
        b.wait("Keep these private", 10);
        b.press("enter");
        b.wait("Words 1 to 6", 10);
        holds(b, "the words");
        ends(b, "words from a code", nothing_secret);
        b.press("cancel");
        b.wait("Type the words", 10);
        nothing_secret(b, "words from a code, after Cancel");
    }

    b.load(&files.state("wallet"));
    menu(b, "Check a backup");
    b.wait("Type the words", 10);
    if matches!(b.model, Model::Q) {
        menu(b, "Scan the words");
        scan(b, digits(&words).as_bytes());
    } else {
        b.press("enter");
        b.mk4_steps(&mk4::word_steps(words.words()));
        b.press("0");
    }
    b.wait("Passphrase", 10);
    b.text_keys("TREZOR");
    holds(b, "the words");
    holds(b, "the passphrase");
    ends(b, "the check of a backup", nothing_secret);
    b.finish_characters();
    b.wait("The backup is right", 60);
    something_secret(b, "with the answer about a backup");
    b.press("enter");
    b.wait("Wallet 1ddb040f", 10);
    let wallet = b.d.save_state().expect("a checkpoint");
    menu(b, "Forget the words");
    b.wait("For test coins only", 10);
    nothing_secret(b, "the check of a backup, after Forget the words");
    b.d.load_state(&wallet).expect("restore the checkpoint");
    switched_off(b, true, |b| menu(b, "Switch off"));
}
