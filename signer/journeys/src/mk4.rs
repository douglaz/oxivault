//! The signer and its 12 keys on the emulated Mk4.

use crate::bench::Bench;
use crate::common::scenes::Scene;
use crate::common::{pages, payment, WORDS};
use crate::roads::{self, Files};
use crate::signer;
use crate::twin;

fn digits(word: &str) -> String {
    word.bytes()
        .map(|letter| {
            char::from(match letter {
                b'a'..=b'c' => b'2',
                b'd'..=b'f' => b'3',
                b'g'..=b'i' => b'4',
                b'j'..=b'l' => b'5',
                b'm'..=b'o' => b'6',
                b'p'..=b's' => b'7',
                b't'..=b'v' => b'8',
                _ => b'9',
            })
        })
        .collect()
}

pub fn unlock_steps() -> String {
    let mut steps = String::from("enter\nenter\n");
    steps += &word_steps(WORDS.split(' '));
    steps + "type 0\n" + &character_steps("TREZOR")
}

fn word_steps<'a>(words: impl IntoIterator<Item = &'a str>) -> String {
    let mut steps = String::new();
    for word in words {
        let code = digits(word);
        let position = bip39::Language::English
            .word_list()
            .iter()
            .filter(|candidate| digits(candidate).starts_with(&code))
            .position(|&candidate| candidate == word)
            .expect("the chosen word");
        steps += &format!("type {code}\nenter\n");
        if position > 0 {
            steps += &format!("type {}\n", "8".repeat(position));
        }
        steps += "enter\n";
    }
    steps
}

pub fn character_steps(text: &str) -> String {
    let mut steps = String::new();
    for letter in text.bytes() {
        assert!(matches!(letter, b' '..=b'~'));
        let (key, first) = [('2', b'A'), ('4', b'a'), ('6', b'0')]
            .into_iter()
            .min_by_key(|&(_, first)| letter.abs_diff(first))
            .expect("a character group");
        let distance = usize::from(letter.abs_diff(first));
        let (page, row) = if letter < first {
            ("7", "5")
        } else {
            ("9", "8")
        };
        steps += &format!(
            "type {key}{}{}\nenter\n",
            page.repeat(distance / 4),
            row.repeat(distance % 4)
        );
    }
    steps
}

pub fn first(b: &mut Bench, files: &Files, official: &[u8]) {
    let image = files.image("signer");
    roads::insert(b, &image);
    roads::install_ours(b, &image);
    b.save(&files.state("signer"));

    let payment = payment();
    let next = pages(&payment).len() - 1;
    let script = unlock_steps() + &format!(
        "type 0\nenter\nshot wallet\nenter 2\nenter {next}\nshot ready\nenter 30\nshot still-ready\ntype 3\nenter\nshot saved\nenter\ndown\nenter\n"
    );
    let scene = Scene {
        files: vec![("payment.psbt".into(), payment)],
        script,
        locked: true,
    };
    let (_, done) = twin::play(b, "signer", &scene);
    let shot = |name| &done.shots.iter().find(|(n, _)| n == name).unwrap().1;
    assert_eq!(shot("ready"), shot("still-ready"), "OK signed the payment");
    b.wait("Wallet 1ddb040f", 60);
    b.save(&files.state("wallet"));

    let oversized = Scene {
        files: vec![(
            "large.psbt".into(),
            vec![0; oxivault_signer_screen::LARGEST + 1],
        )],
        script: String::from("enter 2\nshot limit\n"),
        locked: false,
    };
    twin::play(b, "file-limit", &oversized);
    assert!(b.says("The file is too large."));
    b.press("enter");
    b.wait("Wallet 1ddb040f", 10);

    b.card(0, &[("firmware.dfu", official)]);
    signer::menu(b, "Update");
    b.wait("File 1 of 1", 60);
    signer::nothing_secret(b, "after leaving the signer for the updater");
    roads::back_by_card(b, official);
}

pub fn words_exit(b: &mut Bench, files: &Files) {
    b.load(&files.state("signer"));
    let script = String::from("enter\nenter\n") + &word_steps(WORDS.split(' ').take(11));
    b.mk4_steps(&script);
    b.wait("Word 12", 10);
    b.press("cancel");
    b.wait("Word 11", 10);
    b.press("1");
    b.wait("Discard this entry?", 10);
    b.press("cancel");
    b.wait("Word 11", 10);
    b.press("1");
    b.wait("Discard this entry?", 10);
    signer::menu(b, "Discard");
    b.wait("Type the words", 10);
    signer::nothing_secret(b, "after discarding the confirmed words");

    b.load(&files.state("signer"));
    b.unlock_but_for_enter();
    b.wait("Passphrase", 10);
    b.press("cancel");
    b.wait("5 chars", 10);
    b.press("0");
    b.wait("Passphrase: 5", 10);
    b.press("cancel");
    b.wait("5 chars", 10);
    b.press("1");
    b.wait("Discard this entry?", 10);
    signer::menu(b, "Discard");
    b.wait("Word 13", 10);
    b.press("1");
    b.wait("Discard this entry?", 10);
    signer::menu(b, "Discard");
    b.wait("Type the words", 10);
    signer::nothing_secret(b, "after discarding the passphrase and words");
}

pub fn dice(b: &mut Bench, files: &Files, length: &str) {
    use bitcoin::hashes::{sha256, Hash};

    let (bytes, roll_count) = match length {
        "12" => (16, 50),
        "24" => (32, 99),
        _ => panic!("unknown number of dice words: {length}"),
    };
    let rolls = &include_str!("../../compare/data/dice.txt")[..roll_count];
    let digest = sha256::Hash::hash(rolls.as_bytes()).to_byte_array();
    let words = bip39::Mnemonic::from_entropy(&digest[..bytes]).expect("the dice words");
    b.load(&files.state("signer"));
    b.press("enter");
    b.wait("Type the words", 10);
    signer::menu(b, "New words from dice");
    b.wait("How many words?", 10);
    signer::menu(b, &format!("{length} words"));
    b.wait("Throw the dice", 10);
    b.mk4_steps(&format!("type {rolls}"));
    b.wait(&format!("Throws: {roll_count}"), 10);
    b.press("0");
    b.wait("Discard this entry?", 10);
    b.press("enter");
    b.wait(&format!("Throws: {roll_count}"), 10);
    b.press("enter");
    b.wait("Keep these private", 60);
    b.press("enter");
    let expected: Vec<_> = words.words().collect();
    for (i, six) in expected.chunks(6).enumerate() {
        b.wait(&format!("Words {} to {}", 6 * i + 1, 6 * i + six.len()), 10);
        let page = b.ours().expect("the dice words");
        for (shown, wanted) in page.rows.iter().zip(six) {
            assert_eq!(shown.split_whitespace().last(), Some(*wanted));
        }
        b.picture(&format!("dice-{i}"));
        b.press("enter");
    }
    b.wait("Word 1", 10);
    b.mk4_steps(&word_steps(words.words()));
    b.press("0");
    b.wait("Passphrase", 10);
    b.finish_characters();
    b.wait("Wallet ", 120);
    b.picture("dice-wallet");
    signer::menu(b, "Forget the words");
    b.wait("For test coins only", 10);
    signer::nothing_secret(b, "after leaving the dice wallet");
}

pub fn times(b: &mut Bench, files: &Files) {
    use crate::bench::MS;
    let measure = |b: &mut Bench, key, page| {
        let from = b.d.now_ns();
        b.press(key);
        b.wait(page, 60);
        let ms = (b.d.now_ns() - from) / MS;
        println!("{page}: {ms} ms, stack {} bytes", signer::stack_used(b));
        assert!(ms <= 5000, "{page}: more than five seconds between pages");
    };
    let payment = payment();
    b.load(&files.state("wallet"));
    b.card(0, &[("payment.psbt", &payment)]);
    measure(b, "enter", "Which file?");
    measure(b, "enter", "Output 1");
    for _ in 1..pages(&payment).len() {
        b.press("enter");
        b.settle();
    }
    b.wait("3 sign", 10);
    measure(b, "3", "Save to the card");
    measure(b, "enter", "Saved");
}
