//! The signer and its 12 keys on the emulated Mk4.

use crate::bench::{Bench, MS};
use crate::common::scenes::{self, Scene};
use crate::common::{pages, payment, WORDS};
use crate::roads::{self, Files};
use crate::signer;
use crate::twin;
use oxivault_signer_screen::{oled, Screen};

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

pub fn word_steps<'a>(words: impl IntoIterator<Item = &'a str>) -> String {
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

pub fn scene(name: &str) -> Scene {
    let mut scene = scenes::scene(name);
    let typed = || String::from("enter 2\n");
    let unlocked = "type 0\nenter\n";
    scene.script = match name {
        "message" => scene.script.replace("type y", "type 3"),
        "journey" => scene
            .script
            .replace("type y", "type 3")
            .replace("down 2", "down"),
        "words" => {
            typed() + "type 9327\nenter\nshot list\ndown 3\nenter\nshot chosen\ncancel\ncancel\n"
        }
        "wrong-words" => {
            let words = WORDS.strip_suffix("yellow").unwrap().split_whitespace();
            typed()
                + &word_steps(words.chain(["zoo"]))
                + "type 0\n"
                + unlocked
                + "shot refused\nenter\ncancel\n"
                + &word_steps(["yellow"])
                + "type 0\n"
                + &character_steps("TREZOR")
                + unlocked
        }
        "passphrase" => {
            let long = scenes::long_passphrase();
            typed()
                + &word_steps(WORDS.split_whitespace())
                + "type 0\n"
                + &character_steps(&long[..127])
                + "type 0\nshot full\n"
        }
        "other-wallet" => unlock_steps() + &character_steps("2") + unlocked + "enter 3\n",
        "files" => "enter\ndown 10\nup 20\nenter\nenter 3\ntype 3\nenter 4\ndown\nenter\n".into(),
        "account" => "down\nenter 2\ntype 21\ncancel 2\nenter 3\ndown\nenter\n".into(),
        "taproot-account" => "down\nenter\ndown\nenter 4\ndown\nenter\n".into(),
        "words-code" => {
            let backup = |words: &str, passphrase: &str| {
                let steps =
                    word_steps(words.split(' ')) + "type 0\n" + &character_steps(passphrase);
                format!("down 7\nenter\nenter\n{steps}{unlocked}enter\n")
            };
            scene.locked = false;
            scene.files.clear();
            backup(WORDS, "TREZOR")
                + &backup(WORDS, "TREZOR2")
                + &backup(&WORDS.replace("year", "absent"), "TREZOR")
        }
        "start" => {
            scene.locked = true;
            "enter\ndown 3\nenter\ncancel\n".into()
        }
        "locked" => {
            scene.files.clear();
            "tick 1200\nenter\n".into()
        }
        "outputs" | "no-payment" | "refusals" | "cancelled" | "no-previous" | "no-file"
        | "too-large" => scene.script,
        _ => panic!("no Mk4 scene {name}"),
    };
    scene
}

pub fn check_word_list(b: &mut Bench) {
    b.mk4_steps("enter\nenter\ntype 9327\nenter");
    let list = b.ours().expect("the list of candidate seed words");
    assert_eq!(
        list.rows,
        ["9327", "weapon", "wear", "weasel", "year", "zebra"],
        "the offered words are wrong"
    );
}

pub fn quiet(b: &mut Bench, files: &Files) {
    b.load(&files.state("signer"));
    quiet_on_words(b);
    b.load(&files.state("signer"));
    quiet_on_entry(b);
    b.load(&files.state("wallet"));
    assert!(signer::secrets_in(b)
        .iter()
        .any(|hit| hit.starts_with("a private key")));
    wait_for_lock(b);
    signer::nothing_secret(b, "quiet with a wallet open");
}

fn quiet_on_words(b: &mut Bench) {
    let script = String::from("enter\nenter\n") + &word_steps(WORDS.split_whitespace().take(2));
    b.mk4_steps(&script);
    let before = crate::oled::read_ram(b.d.wallet()).expect("seed words in the OLED controller");
    assert_eq!(before.rows[5], "winner");
    assert!(signer::secrets_in(b)
        .iter()
        .any(|hit| hit.starts_with("the words")));
    wait_for_lock(b);
    signer::nothing_secret(b, "quiet on a page with a seed word");
}

fn quiet_on_entry(b: &mut Bench) {
    b.unlock_but_for_enter();
    b.press("0");
    b.wait("Passphrase: 6", 10);
    let before =
        crate::oled::read_ram(b.d.wallet()).expect("the passphrase in the OLED controller");
    assert_eq!(before.rows[0], "TREZOR");
    let found = signer::secrets_in(b);
    assert!(found.iter().any(|hit| hit.contains("passphrase")));
    assert!(found.iter().any(|hit| hit.starts_with("the words")));
    wait_for_lock(b);
    signer::nothing_secret(b, "quiet while entering words and a passphrase");
}

pub fn wait_for_lock(b: &mut Bench) {
    let start = b.d.now_ns();
    b.run(299_000);
    assert!(!b.says("Locked"), "locked before five minutes");
    b.wait("Locked", 7);
    let elapsed = (b.d.now_ns() - start) / MS;
    println!("Locked after {elapsed} ms without a key");
    let mut expected = [0; oled::WIDTH * oled::HEIGHT / 8];
    oled::draw(
        &Screen {
            title: b"Locked",
            rows: oxivault_signer_screen::wrap(
                "No key was pressed for five minutes. The words have been forgotten.",
            ),
            left: b"X back",
            right: b"OK go on",
            ..Screen::default()
        },
        |bank, columns| expected[bank * oled::WIDTH..][..oled::WIDTH].copy_from_slice(columns),
    );
    assert!(
        crate::oled::ram(b.d.wallet()) == expected,
        "OLED RAM retains a previous page"
    );
    b.picture("quiet-lock");
}

pub fn spoiled(b: &mut Bench, files: &Files, what: &str) {
    let image = files.image(&format!("spoiled-{what}"));
    roads::insert(b, &image);
    roads::install_ours(b, &image);
    match what {
        "oled" => roads::seen(what, "OLED RAM retains a previous page", || {
            quiet_on_words(b)
        }),
        "words" => roads::seen(what, "the offered words are wrong", || check_word_list(b)),
        "ok" => {
            b.unlock();
            let wallet = b.d.save_state().expect("a test wallet");
            b.card(0, &[("pay.psbt", &payment())]);
            roads::seen("ok-payment", "OK left Sign this transaction?", || {
                signer::signed(b)
            });
            b.d.load_state(&wallet).expect("restore the test wallet");
            let body = include_str!("../../compare/data/shared-approval.txt")
                .lines()
                .nth(1)
                .unwrap();
            let checksum = oxivault_signer_core::descriptor_checksum(body.as_bytes()).unwrap();
            let list = format!("{body}#{}", std::str::from_utf8(&checksum).unwrap());
            b.card(0, &[("list.wallet", list.as_bytes())]);
            signer::menu(b, "Shared wallets");
            b.wait("Open from the card", 10);
            b.press("enter");
            b.wait("Which file?", 10);
            b.press("enter");
            b.wait("2 of 3", 60);
            for _ in 0..10 {
                b.press("enter");
                b.settle();
            }
            b.wait("3 approve", 10);
            roads::seen("ok-list", "OK left Approve shared wallet", || {
                signer::mk4_ok_does_nothing(b)
            });
        }
        _ => panic!("no Mk4 fault {what}"),
    }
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
    b.load(&files.state("signer"));
    dice_on(b, length);
}

pub fn dice_on(b: &mut Bench, length: &str) {
    use bitcoin::hashes::{sha256, Hash};

    let (bytes, roll_count) = match length {
        "12" => (16, 50),
        "24" => (32, 99),
        _ => panic!("unknown number of dice words: {length}"),
    };
    let rolls = &include_str!("../../compare/data/dice.txt")[..roll_count];
    let digest = sha256::Hash::hash(rolls.as_bytes()).to_byte_array();
    let words = bip39::Mnemonic::from_entropy(&digest[..bytes]).expect("the dice words");
    let before = signer::lasting(b);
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
    crate::paper::draw(b, &words, |b, bits| {
        crate::paper::ends(b, "the last part of the code", |b, when| {
            signer::dice_secrets(b, rolls, &words, &before, false);
            signer::no_code(b, bits, when);
        });
    });
    b.wait("Passphrase", 10);
    b.finish_characters();
    b.wait("Wallet ", 120);
    b.picture("dice-wallet");
    signer::dice_secrets(b, rolls, &words, &before, true);
    signer::menu(b, "Forget the words");
    b.wait("For test coins only", 10);
    signer::dice_secrets(b, rolls, &words, &before, false);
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
