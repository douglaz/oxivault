//! The journeys S1 to S9 of the specification: the signer as the normal part, on the unit that the
//! official firmware has set up.

use crate::bench::{Bench, MS};
use crate::common::scenes::{self, scene, Scene};
use crate::common::{at, payment, psbt, psbt_among, shop, Card, To, WORDS};
use crate::roads::{self, Files};
use crate::twin;
use oxivault_signer_core::{Model, MAX_INPUTS, MAX_OUTPUTS};
use oxivault_signer_screen::{Color, BODY, BODY_AT, WIDTH};
use rsemu_dev_stm32::watch;
use std::collections::HashMap;
use std::path::Path;
use std::sync::atomic::Ordering;

/// S1: the trial image's updater installs the signer, the signer signs a file from the card, and its own
/// way to the updater brings the official firmware back.
pub fn first(b: &mut Bench, files: &Files, official: &[u8]) {
    let signer = files.image("signer");
    roads::insert(b, &signer);
    roads::install_ours(b, &signer);
    b.save(&files.state("signer"));
    b.unlock();
    b.save(&files.state("wallet"));
    twin::play(b, "journey", &scene("journey"));
    b.card(0, &[("firmware.dfu", official)]);
    menu(b, "Update");
    b.wait("File 1 of 1", 60);
    nothing_secret(b, "the updater, asked for from the wallet");
    roads::back_by_card(b, official);
}

/// S4: one scene after the other, each from the same start.
pub fn scenes(b: &mut Bench, files: &Files, names: &str) {
    for name in names.split('+') {
        let scene = match b.model {
            Model::Q => scene(name),
            Model::Mk4 => crate::mk4::scene(name),
        };
        b.load(&files.state(if scene.locked { "signer" } else { "wallet" }));
        if matches!(b.model, Model::Mk4) && name == "words" {
            crate::mk4::check_word_list(b);
            b.load(&files.state("signer"));
        }
        let (card, done) = twin::play(b, name, &scene);
        if matches!(name, "message" | "message-qr") {
            assert_eq!(card.read("message-signed.psbt"), scenes::message(true));
            assert_eq!(
                b.names().len(),
                2,
                "only one new file after all cancellations"
            );
            let pages: Vec<_> = done
                .frames
                .iter()
                .filter_map(|frame| twin::seen_page(b.model, frame))
                .filter(|page| page.title.starts_with("Message") || page.title.starts_with("Sign "))
                .collect();
            let first = pages
                .iter()
                .rposition(|p| p.title == "Sign a message")
                .unwrap();
            let review = &pages[first..first + 4];
            assert_eq!(review[0].rows[0], "No payment.");
            assert_eq!(
                review[1].rows.concat().replace(' ', ""),
                "tb1qgasxfrw8u5cj3gk7dm4sfk06c25xc2k9plgvjym/84h/1h/0h/1/4"
            );
            assert_eq!(review[2].rows.concat(), "Hello␣World");
            assert_eq!(review[3].title, "Sign this message?");
        }
        if name == "words-code" {
            let pages = || {
                done.frames
                    .iter()
                    .filter_map(|f| twin::seen_page(b.model, f))
            };
            let said = |title| pages().filter(|page| page.title == title).count();
            let answers = [said("The backup is right"), said("Not the same wallet")];
            assert_eq!(answers, [1, 2], "the check of a backup");
        }
    }
}

/// S2: files from somewhere else. The name says the way: from the card or from QR codes, and back.
pub fn payments(b: &mut Bench, files: &Files, folder: &Path, out: &Path) {
    let mut names: Vec<_> = std::fs::read_dir(folder)
        .expect("the payments")
        .map(|entry| entry.expect("a file").path())
        .filter(|path| path.extension().is_some_and(|e| e == "psbt"))
        .collect();
    names.sort();
    let approve = if matches!(b.model, Model::Mk4) {
        '3'
    } else {
        'y'
    };
    for path in names {
        let name = path.file_stem().and_then(|n| n.to_str()).expect("a name");
        let file = std::fs::read(&path).expect("the payment");
        let next = crate::common::pages(&file).len() - 1;
        let codes = scenes::codes(&file);
        let (put, take) = name.split_once('-').expect("two ways");
        let start = match put {
            _ if put.starts_with("card") => "enter\nenter\n",
            _ => "down\nenter\nscan codes\n",
        };
        let mut scene = Scene {
            files: vec![
                ("a.psbt".into(), file.clone()),
                ("codes".into(), codes.join(&b'\n')),
            ],
            script: format!("{start}enter {next}\ntype {approve}\n"),
            locked: false,
        };
        if take == "card" {
            scene.script += "enter\nenter\n";
        } else {
            // A picture of each code. They go to a reader that knows nothing of this program.
            scene.script += "down\nenter\n";
            let end = twin::simulated(&Card::of(&scene), &scene);
            let last = oxivault_signer_simulator::read(end.frames.last().expect("a code"));
            let count: usize = last.expect("a code").rows[3].parse().expect("a number");
            scene.script += &"shot code\ntick\n".repeat(count);
        }
        b.load(&files.state("wallet"));
        let folder = out.join(name);
        b.pictures_to(&folder);
        twin::play(b, name, &scene);
        for saved in b.names() {
            std::fs::write(folder.join(&saved), b.saved(&saved)).expect("a copy");
        }
        b.pictures_to(out);
    }
    // Non-key-path fields, wrong claims and unsafe mixtures. Compare
    // refusal pages pixel for pixel and check the card is unchanged.
    for entry in folder.join("bad").read_dir().expect("refusals") {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_str().unwrap();
        let file = std::fs::read(&path).unwrap();
        let mut script = String::from("enter 2\n");
        if name == "signed" {
            let next = crate::common::pages(&file).len() - 1;
            script += &format!("enter {next}\ntype {approve}\n");
        }
        let scene = Scene {
            files: vec![("bad.psbt".into(), file)],
            script,
            locked: false,
        };
        b.load(&files.state("wallet"));
        twin::play(b, name, &scene);
        assert!(b.says("Refused"), "{name}");
        assert_eq!(b.names().len(), 1);
    }
}

/// Dice setup, in both lengths and with a cut or cancellation at every page of the longer setup.
pub fn dice(b: &mut Bench, files: &Files, mode: &str) {
    use bip39::Mnemonic;
    use bitcoin::hashes::{sha256, Hash};

    let (length, count, exits) = match mode {
        "12" => (12, 50, false),
        "24" => (24, 256, false),
        "exits" => (24, 99, true),
        _ => panic!("unknown dice journey {mode}"),
    };
    let all = include_str!("../../compare/data/dice.txt").trim_end();
    let rolls = &all[..count];
    let digest = sha256::Hash::hash(rolls.as_bytes()).to_byte_array();
    let mut entropy = digest[..length / 3 * 4].to_vec();
    let mnemonic = Mnemonic::from_entropy(&entropy).unwrap();
    let words: Vec<_> = mnemonic.words().collect();
    entropy[2] ^= 1;
    let wrong = Mnemonic::from_entropy(&entropy).unwrap();
    let wrong_at = words
        .iter()
        .copied()
        .zip(wrong.words())
        .position(|(a, b)| a != b)
        .unwrap()
        + 1;
    assert!(wrong_at > 1 && wrong_at <= length);
    let seed = mnemonic.to_seed("");
    let secp = bitcoin::secp256k1::Secp256k1::new();
    let master = bitcoin::bip32::Xpriv::new_master(bitcoin::NetworkKind::Test, &seed).unwrap();
    let wallet = format!("Wallet {}", master.fingerprint(&secp));
    let mut secrets = Secrets::dice(rolls, &mnemonic);
    let repeated = "345612".repeat(17);
    secrets.add("repeated dice throws", repeated.as_bytes(), false);
    secrets.add(
        "words with the wrong word",
        wrong.to_string().as_bytes(),
        false,
    );
    // An individual packed word occurs in the public word list; two adjacent entries identify a copy.
    let packed: Vec<_> = words
        .iter()
        .flat_map(|word| {
            let mut bytes = [0; 8];
            bytes[8 - word.len()..].copy_from_slice(word.as_bytes());
            bytes.reverse();
            bytes
        })
        .collect();
    let pairs: std::collections::HashSet<[u8; 16]> = packed
        .windows(16)
        .step_by(8)
        .map(|pair| pair.try_into().unwrap())
        .collect();
    b.load(&files.state("signer"));
    b.blank_card(0);
    b.wait("For test coins only", 60);
    let flash_before = roads::flash(b, 0x0800_0000, 2 << 20);
    let pictures = std::cell::RefCell::new(Vec::<Vec<u8>>::new());
    let inspect = |b: &Bench, place: &str, open: bool| {
        if let Some(frame) = b.frame() {
            for picture in pictures.borrow().iter() {
                assert!(
                    !frame.windows(picture.len()).any(|pixels| pixels == picture),
                    "{place}: a secret still on the display"
                );
            }
        }
        let mut found = 0;
        for (name, _, bytes) in memories(b) {
            if name == "the flash" {
                // A short fragment can occur in the installed programs. Compare every flash byte.
                assert!(bytes == flash_before, "{place}: the flash was changed");
                continue;
            }
            let detected = secrets.find(&bytes);
            for (_, kind) in detected {
                assert!(
                    open && name == "the inner memory"
                        && matches!(kind, "private key" | "chain code"),
                    "{place}: {kind} in {name}"
                );
                found += 1;
            }
            assert!(
                !bytes
                    .windows(16)
                    .any(|part| pairs.contains(<&[u8; 16]>::try_from(part).unwrap())),
                "{place}: packed words in {name}"
            );
            for picture in pictures.borrow().iter() {
                assert!(
                    !bytes.windows(picture.len()).any(|pixels| pixels == picture),
                    "{place}: a word picture in {name}"
                );
            }
        }
        assert_eq!(found > 0, open, "{place}");
        println!("{place}: searched inner and outer memory, flash, retained registers and card");
    };
    let stop = |b: &mut Bench, page: &str| {
        b.picture(page);
        if page == "throws" || page == "code" || page.starts_with("backup-") {
            let frame = b.frame().expect("the secret picture");
            let row = oxivault_signer_screen::WIDTH / 4;
            let top = oxivault_signer_screen::BODY_AT.1;
            let line = if page == "throws" { 3 } else { 0 };
            let from = (top + line * oxivault_signer_screen::BODY.height + 6) * row;
            let strip = &frame[from..from + 12 * row];
            let ink = strip.iter().position(|byte| *byte != 0).expect("letters");
            pictures.borrow_mut().push(strip[ink..].to_vec());
        }
        if exits {
            let snapshot = b.d.save_state().expect("a checkpoint");
            b.press("cancel");
            if page == "throws" {
                // One key too many costs nothing.
                b.wait("Forget the throws?", 10);
                b.press("enter");
                b.wait(&format!("Throws: {count}"), 10);
                b.press("cancel");
                b.wait("Forget the throws?", 10);
                b.press("down");
                b.press("enter");
            }
            if page == "code" {
                b.wait("Draw them as a code?", 10);
                b.press("cancel");
                b.wait("Passphrase", 10);
                b.press("cancel");
            }
            b.wait("Type the words", 10);
            inspect(b, &format!("after cancelling {page}"), false);
            b.d.load_state(&snapshot).expect("restore checkpoint");
            b.d.wallet_mut().power_cycle().expect("off and on");
            b.wait_for("the outer memory after reset", 60, |b| {
                b.d.wallet().peek(0x9000_0000, &mut [0; 4])
            });
            inspect(b, &format!("after cutting power at {page}"), false);
            if page == "backup-0" {
                // Also let the boot program bring up the signer once with the words gone.
                b.wait("For test coins only", 60);
                inspect(b, "after starting again", false);
                b.d.load_state(&snapshot).expect("restore checkpoint");
                b.goto(NOWHERE);
                b.wait("stopped by a mistake", 60);
                inspect(b, "after a crash with the words on the screen", false);
            }
            b.d.load_state(&snapshot).expect("restore checkpoint");
        }
    };
    let choose = |b: &mut Bench| {
        menu(b, "New words from dice");
        b.wait("How many words?", 10);
    };
    let start = |b: &mut Bench| {
        if length == 24 {
            b.press("down");
        }
        b.press("enter");
        b.wait("Throw the dice", 10);
    };

    b.press("enter");
    b.wait("New words from dice", 10);
    b.picture("start-menu");
    choose(b);
    stop(b, "length");
    start(b);
    b.keys(&repeated[..12]);
    b.wait("Throws: 12", 10);
    b.press("enter");
    assert!(
        b.says("Throw the dice"),
        "too few throws should keep the page"
    );
    if exits {
        b.keys(&repeated[12..99]);
        b.press("enter");
        b.wait("Bad dice", 10);
        stop(b, "bad-dice");
        b.press("enter");
        b.wait("New words from dice", 10);
        choose(b);
        start(b);
    } else {
        for _ in 0..12 {
            b.press("delete");
        }
    }
    b.keys(&rolls[..rolls.len() - 1]);
    b.press("6");
    b.press("delete");
    b.keys(&rolls[rolls.len() - 1..]);
    b.wait(&format!("Throws: {count}"), 10);
    assert!(b.says(&rolls[rolls.len() - 8..]));
    stop(b, "throws");
    let began = b.d.now_ns();
    let resets = watch::RESETS.load(Ordering::Relaxed);
    b.press("enter");
    b.wait("Keep these private", 10);
    println!(
        "{length} words from {count} throws in {} ms",
        (b.d.now_ns() - began) / MS
    );
    assert_eq!(
        watch::RESETS.load(Ordering::Relaxed),
        resets,
        "unexpected reset while making words"
    );
    stop(b, "privacy");
    let copy = |b: &mut Bench, shots| {
        for (page, group) in words.chunks(6).enumerate() {
            let first = page * 6 + 1;
            let end = first + 5;
            b.wait(&format!("Words {first} to {end}"), 10);
            let text = b.ours().expect("words on the display");
            for (i, (row, word)) in text.rows.iter().zip(group).enumerate() {
                assert_eq!(
                    row.split_ascii_whitespace().collect::<Vec<_>>(),
                    [(first + i).to_string().as_str(), *word]
                );
            }
            if shots {
                stop(b, &format!("backup-{page}"));
            }
            b.press(if end == length { "enter" } else { "down" });
        }
    };
    let type_words = |b: &mut Bench, mnemonic: &Mnemonic, skip| {
        for word in mnemonic.words().skip(skip) {
            b.keys(&word[..word.len().min(4)]);
            b.press("enter");
        }
        b.press("enter");
    };
    b.press("enter");
    copy(b, true);
    b.wait("Word 1", 10);
    let entered = if exits {
        for word in wrong.words().take(2) {
            b.keys(&word[..word.len().min(4)]);
            b.press("enter");
        }
        b.wait("Word 3", 10);
        2
    } else {
        0
    };
    stop(b, "type-again");
    type_words(b, &wrong, entered);
    b.wait(&format!("Word {wrong_at} is wrong"), 10);
    stop(b, "wrong-word");
    b.press("enter");
    copy(b, false);
    type_words(b, &mnemonic, 0);
    crate::paper::draw(b, &mnemonic, |b, bits| {
        stop(b, "code");
        if exits {
            crate::paper::ends(b, "the last part of the code", |b, when| {
                inspect(b, when, false);
                no_code(b, bits, when);
            });
        }
    });
    b.wait("Passphrase", 10);
    stop(b, "passphrase");
    b.press("enter");
    b.wait(&wallet, 10);
    println!("dice setup used {} bytes of stack", stack_used(b));
    assert!(stack_used(b) < 64 << 10);
    inspect(b, "with the wallet open", true);
    assert!(b.names().is_empty(), "dice setup wrote to the card");
    if exits {
        let snapshot = b.d.save_state().expect("a checkpoint");
        menu(b, "Forget the words");
        b.wait("For test coins only", 10);
        inspect(b, "after Forget the words", false);
        b.d.load_state(&snapshot).expect("restore checkpoint");
        menu(b, "Update");
        b.wait("There is no firmware on this card", 60);
        inspect(b, "at the updater", false);
        b.d.load_state(&snapshot).expect("restore checkpoint");
        b.goto(NOWHERE);
        b.wait("stopped by a mistake", 60);
        inspect(b, "after a crash", false);
        b.d.load_state(&snapshot).expect("restore checkpoint");
        b.d.wallet_mut().external_power(false).expect("the power");
        menu(b, "Switch off");
        b.wait_for("the end of the power", 10, |b| b.power_cut());
        inspect(b, "after Switch off", false);
    }
}

/// Everything secret that belongs to the test words, and to the keys of [`payment`], in all the ways that
/// the chip may keep it: as it is, back to front, and in words of 4 or 8 bytes.
struct Secrets(HashMap<[u8; 8], &'static str>);

impl Secrets {
    fn new() -> Self {
        let mut all = Secrets(HashMap::new());
        let typed: String = WORDS.split(' ').map(|w| &w[..4]).collect();
        all.add("the words", WORDS.as_bytes(), false);
        all.add("the letters of the words", typed.as_bytes(), false);
        all.code(
            "the words in a code",
            &bip39::Mnemonic::parse(WORDS).unwrap(),
        );
        let keys = crate::keys::all();
        for (what, bytes) in keys {
            all.add(what, &bytes, true);
        }
        all
    }

    /// What a wallet from dice, without a passphrase, leaves nowhere but in the open wallet.
    fn dice(rolls: &str, words: &bip39::Mnemonic) -> Self {
        use bitcoin::hashes::{sha256, Hash};
        let mut all = Secrets(HashMap::new());
        let digest = sha256::Hash::hash(rolls.as_bytes()).to_byte_array();
        let checksum = sha256::Hash::hash(&words.to_entropy()).to_byte_array();
        let seed = words.to_seed("");
        let master = bitcoin::bip32::Xpriv::new_master(bitcoin::NetworkKind::Test, &seed).unwrap();
        all.add("dice throws", rolls.as_bytes(), false);
        all.add("dice digest", &digest, true);
        all.add("dice checksum", &checksum, true);
        all.add("dice words", words.to_string().as_bytes(), false);
        all.code("dice words in a code", words);
        all.add("dice seed", &seed, true);
        all.add("private key", &master.private_key.secret_bytes(), true);
        all.add("chain code", master.chain_code.as_bytes(), true);
        all
    }

    /// The digits of a code of these words, and the bytes of the short form.
    fn code(&mut self, what: &'static str, words: &bip39::Mnemonic) {
        self.add(what, crate::paper::digits(words).as_bytes(), false);
        self.add(what, &words.to_entropy(), true);
    }

    /// The keys of all signers in a descriptor, as text and as the numbers in it, and an address.
    fn list(descriptor: &str, address: &str) -> Self {
        let mut all = Secrets(HashMap::new());
        all.add("an address", address.as_bytes(), false);
        for part in descriptor.split(']').skip(1) {
            let text = part.split('/').next().unwrap();
            let key: bitcoin::bip32::Xpub = text.parse().expect("a key of the list");
            all.add("the text of a key", text.as_bytes(), false);
            all.add("a chain code of the list", key.chain_code.as_bytes(), true);
            all.add(
                "a point of the list",
                &key.public_key.serialize()[1..],
                true,
            );
        }
        all
    }

    fn add(&mut self, what: &'static str, bytes: &[u8], number: bool) {
        let turned = |size: usize| -> Vec<u8> {
            let words = bytes.chunks_exact(size);
            words.flat_map(|word| word.iter().rev().copied()).collect()
        };
        let mut forms = vec![bytes.to_vec()];
        if number {
            forms.extend([turned(bytes.len()), turned(4), turned(8)]);
        }
        for form in forms {
            for eight in form.windows(8) {
                self.0.insert(eight.try_into().unwrap(), what);
            }
        }
    }

    /// Where any eight bytes of a secret are in these, or the passphrase, which is shorter.
    fn find(&self, bytes: &[u8]) -> Vec<(usize, &'static str)> {
        let places = bytes.windows(8).enumerate();
        places
            .filter_map(|(at, eight)| match eight.starts_with(b"TREZOR") {
                true => Some((at, "the passphrase")),
                false => Some((at, *self.0.get(eight)?)),
            })
            .collect()
    }
}

/// All memories of the unit: the inner ones, the outer one, the flash, and the card.
pub(crate) fn memories(b: &Bench) -> Vec<(&'static str, u64, Vec<u8>)> {
    let part = |name, from: u64, length| (name, from, roads::flash(b, from, length));
    let mut all = vec![
        part("the inner memory", 0x2000_0000, 640 << 10),
        part("the outer memory", 0x9000_0000, 8 << 20),
        part("the flash", 0x0800_0000, 2 << 20),
        part("the registers that stay", 0x4000_2850, 32 * 4),
    ];
    if let Some(card) = b.d.wallet().card(0) {
        all.push(("the card", 0, card));
    }
    all
}

pub(crate) fn secrets_in(b: &Bench) -> Vec<String> {
    found_in(b, &Secrets::new())
}

/// Nothing of the squares of a code, of which these are the bits.
pub(crate) fn no_code(b: &Bench, bits: &[u8], when: &str) {
    let mut code = Secrets(HashMap::new());
    // The corners of every code are the same.
    code.add("the squares of the code", &bits[25..bits.len() - 25], false);
    let found = found_in(b, &code);
    assert!(found.is_empty(), "{when}: {found:#?}");
}

fn found_in(b: &Bench, secrets: &Secrets) -> Vec<String> {
    let mut found = vec![];
    for (name, from, bytes) in memories(b) {
        let places = secrets.find(&bytes);
        let mut kinds: Vec<_> = places.iter().map(|(_, what)| *what).collect();
        kinds.sort();
        kinds.dedup();
        for kind in kinds {
            let mut at = places.iter().filter(|(_, what)| *what == kind);
            let (count, first) = (at.clone().count(), at.next().unwrap().0);
            found.push(format!(
                "{kind} in {name}, {count} places from {:#x}",
                from + first as u64
            ));
        }
    }
    found
}

pub(crate) fn nothing_secret(b: &Bench, when: &str) {
    let found = secrets_in(b);
    assert!(found.is_empty(), "{when}: {found:#?}");
    if matches!(b.model, Model::Mk4) {
        crate::oled::nothing_secret(b, when);
    }
    println!("nothing secret: {when}");
}

/// The flash and the card.
pub(crate) fn lasting(b: &Bench) -> Vec<Vec<u8>> {
    let lasting = memories(b)
        .into_iter()
        .filter(|(name, ..)| matches!(*name, "the flash" | "the card"));
    lasting.map(|(_, _, bytes)| bytes).collect()
}

/// While a wallet from dice is open, only its keys may be found, and only inside. Later nothing.
pub(crate) fn dice_secrets(
    b: &Bench,
    rolls: &str,
    words: &bip39::Mnemonic,
    before: &[Vec<u8>],
    open: bool,
) {
    // The programs on them can have a short piece of the throws or the words, so every byte is compared.
    assert!(lasting(b) == before, "the flash or the card was changed");
    let mut found = found_in(b, &Secrets::dice(rolls, words));
    found.retain(|f| !f.contains("the flash") && !f.contains("the card"));
    println!("the dice wallet, open: {open}: {found:#?}");
    assert!(
        found.iter().any(|f| f.starts_with("private key")) == open,
        "the keys of the dice wallet"
    );
    let allowed = |f: &String| {
        open && f.contains("in the inner memory")
            && (f.starts_with("private key") || f.starts_with("chain code"))
    };
    assert!(found.iter().all(allowed), "secrets of the dice wallet");
}

pub(crate) fn something_secret(b: &Bench, when: &str) {
    let found = secrets_in(b);
    println!("{when}: {found:#?}");
    // The search itself on trial. While the wallet is open its keys must be there, and only inside.
    assert!(
        found.iter().any(|f| f.starts_with("a private key")),
        "{when}"
    );
    assert!(
        found.iter().all(|f| f.contains("the inner memory")),
        "{when}: outside of the chip"
    );
    assert!(
        !found.iter().any(|f| f.contains("the words")
            || f.contains("passphrase")
            || f.contains("seed")
            || f.contains("tweak")
            || f.contains("a child")),
        "{when}: more than the wallet needs: {found:#?}"
    );
}

pub fn word_exits(b: &mut Bench, files: &Files) {
    b.load(&files.state("signer"));
    b.press("enter");
    b.wait("Type the words", 10);
    b.press("enter");
    for word in WORDS.split(' ').take(11) {
        b.keys(&word[..4]);
        b.press("enter");
    }
    b.wait("Word 12", 10);
    assert!(secrets_in(b).iter().any(|hit| hit.contains("the words")));
    b.press("cancel");
    b.wait("Type the words", 10);
    nothing_secret(b, "after cancelling eleven words");

    b.load(&files.state("signer"));
    b.unlock_but_for_enter();
    assert!(secrets_in(b).iter().any(|hit| hit.contains("passphrase")));
    b.press("cancel");
    b.wait("Word 13", 10);
    assert!(secrets_in(b).iter().all(|hit| !hit.contains("passphrase")));
    b.press("cancel");
    b.wait("Type the words", 10);
    nothing_secret(b, "after leaving the passphrase and words");
}

/// S6: what is left of the secrets, and where.
pub fn secrets(b: &mut Bench, files: &Files) {
    let wallet = files.state("wallet");
    for file in [payment(), crate::common::tap_payment(1)] {
        b.load(&wallet);
        something_secret(b, "with a wallet");
        b.card(0, &[("a.psbt", &file)]);
        review_from_card(b);
        something_secret(b, "while reading the payment");
        sign_review(b);
        something_secret(b, "after signing");
        b.press("enter");
        b.wait("Saved", 60);
        b.press("enter");
        b.wait("Save to the card", 60);
        menu(b, "Done");
        b.wait("Forget the words", 60);
        something_secret(b, "after saving");
        menu(b, "Forget the words");
        b.wait("For test coins only", 60);
        nothing_secret(b, "after Forget the words");
    }

    b.load(&wallet);
    // The state may have a card in it, with a firmware file or without.
    b.blank_card(0);
    menu(b, "Update");
    b.wait("There is no firmware on this card", 60);
    nothing_secret(b, "the updater's first page");

    for &cable in if matches!(b.model, Model::Mk4) {
        &[true][..]
    } else {
        &[true, false]
    } {
        b.load(&wallet);
        switched_off(b, cable, |b| menu(b, "Switch off"));
    }
}

/// Switching off from the updater, by its only way, the power button, and from the trial image. Nobody has
/// used the generator of random numbers there, and the boot program has left it switched off.
pub fn off(b: &mut Bench, files: &Files) {
    type Way = fn(&mut Bench);
    let button: Way = |b| b.power_button();
    let ways: [(&str, &str, Way); 3] = [
        ("updater", "the updater", button),
        ("trial", "the trial image", button),
        ("trial", "the menu of the trial image", |b| {
            menu(b, "Switch off")
        }),
    ];
    for (state, place, way) in ways {
        for cable in [true, false] {
            println!("switching off from {place}");
            b.load(&files.state(state));
            watch::NOISE_STOPS.store(true, Ordering::Relaxed);
            switched_off(b, cable, way);
        }
    }
    b.load(&files.state("updater"));
    stays_on(b, button);
}

/// Without a single random word the boot program neither cuts the power nor starts anything. The watchdog
/// resets the chip, also from the updater, and if that does not wake the generator up, the display stays
/// dark. After the power was off, by holding the button, everything is as before.
fn stays_on(b: &mut Bench, how: impl Fn(&mut Bench)) {
    b.d.wallet_mut().external_power(false).expect("the power");
    watch::NOISE_SILENT.store(true, Ordering::Relaxed);
    let resets = watch::RESETS.load(Ordering::Relaxed);
    how(b);
    b.run(1000);
    nothing_secret(b, "dark but still on, because the generator is silent");
    b.wait_for("a reset", 10, |_| {
        watch::RESETS.load(Ordering::Relaxed) == resets + 1
    });
    b.run(5000);
    let dark = b.d.frame().rgba.chunks(4).all(|p| p[..3] == [0; 3]);
    assert!(dark && !b.power_cut());
    watch::NOISE_SILENT.store(false, Ordering::Relaxed);
    b.d.wallet_mut().power_cycle().expect("off and on");
    b.wait_for("its first page", 60, |b| {
        b.says("oxivault trial") || b.says("For test coins only")
    });
}

/// Chooses a row of the wallet's menu, or of the trial image's.
pub fn menu(b: &mut Bench, label: &str) {
    for _ in 0..10 {
        let frame = b.frame().expect("a menu");
        let shown = b.ours().expect("the menu");
        let selected = shown.rows.iter().enumerate().any(|(row, text)| {
            let at = match b.model {
                Model::Q => (BODY_AT.1 + row * BODY.height) * WIDTH / 4,
                Model::Mk4 => (row + 1) * 8 * oxivault_signer_screen::oled::WIDTH / 4,
            };
            text == label && frame[at] >> 6 == Color::White as u8
        });
        if selected {
            b.press("enter");
            return;
        }
        b.press("down");
        b.settle();
    }
    b.picture("menu-stopped");
    panic!("the menu has no selected {label:?}: {:?}", b.ours());
}

pub fn receiving(b: &mut Bench, files: &Files) {
    use bitcoin::bip32::{DerivationPath, Xpriv};
    use bitcoin::secp256k1::Secp256k1;
    use bitcoin::{Address, CompressedPublicKey, Network};
    let mk4 = matches!(b.model, Model::Mk4);
    let index_key = if mk4 { "0" } else { "i" };
    let qr_key = if mk4 { "enter" } else { "q" };
    let seed = bip39::Mnemonic::parse(WORDS).unwrap().to_seed("TREZOR");
    let master = Xpriv::new_master(Network::Testnet, &seed).unwrap();
    let secp = Secp256k1::new();
    for (taproot, kind, purpose) in [(false, "SegWit (tb1q)", 84), (true, "Taproot (tb1p)", 86)] {
        b.load(&files.state("wallet"));
        let enter = |b: &mut Bench| {
            menu(b, "Show an address");
            b.wait("Address type", 10);
            menu(b, kind);
            b.wait("Receiving account", 10);
            b.keys("1");
            b.press("enter");
        };
        let address = |index| {
            let path: DerivationPath = format!("m/{purpose}'/1'/1'/0/{index}").parse().unwrap();
            let key = master
                .derive_priv(&secp, &path)
                .unwrap()
                .private_key
                .public_key(&secp);
            if taproot {
                Address::p2tr(&secp, key.x_only_public_key().0, None, Network::Testnet)
            } else {
                Address::p2wpkh(&CompressedPublicKey(key), Network::Testnet)
            }
            .to_string()
        };
        let check = |b: &mut Bench, index| {
            let title = format!("Address {index}");
            b.wait_for(&title, 5, |b| {
                b.ours().is_some_and(|page| page.title == title)
            });
            let page = b.ours().unwrap();
            assert_eq!(page.rows[..4].concat().replace(' ', ""), address(index));
            assert_eq!(
                page.rows[4..].concat(),
                format!("m/{purpose}h/1h/1h/0/{index}")
            );
        };
        enter(b);
        check(b, 0);
        let before = b.d.now_ns();
        b.d.hold(b.key_name("right")).expect("key");
        while !b.ours().is_some_and(|page| page.title == "Address 1") {
            b.run(5);
            assert!(
                b.d.now_ns() - before < 500 * MS,
                "deriving the next address took 500 ms"
            );
        }
        println!(
            "{kind}: next address in {} ms",
            (b.d.now_ns() - before) / MS
        );
        b.d.release(b.key_name("right")).expect("key");
        check(b, 1);
        b.press("left");
        check(b, 0);
        b.press(index_key);
        b.wait("Address number", 10);
        b.keys("2147483648");
        b.press("enter");
        b.wait("Number is too large", 10);
        b.press("cancel");
        if mk4 {
            // X removes each digit, followed by one more X to leave the number screen.
            for _ in 0..10 {
                b.press("cancel");
            }
        }
        check(b, 0);
        b.press(index_key);
        b.wait("Address number", 10);
        b.keys("2147483647");
        b.press("enter");
        check(b, 2147483647);
        b.picture(&format!("receive-{purpose}"));
        b.press(qr_key);
        let expected = address(2147483647);
        if mk4 {
            b.settle();
            let shown = b.d.frame();
            assert_eq!((shown.width, shown.height), (128, 64));
            // Whether a program can read it is asked in `../../scripts/codes.py`. This is the same place
            // and size, on a lit field: the three corner marks of the code, whose squares have two dots.
            let squares = if taproot { 29 } else { 25 };
            let top = (64 - 2 * squares) / 2;
            let lit = |x: usize, y: usize| shown.rgba[4 * (y * 128 + x)] >= 128;
            assert!((0..16 + 2 * squares).all(|x| lit(x, 0) && lit(x, 63)));
            for (left, up) in [(0, 0), (squares - 7, 0), (0, squares - 7)] {
                for (x, y) in (0..14usize).flat_map(|y| (0..14usize).map(move |x| (x, y))) {
                    let ring = (x / 2).abs_diff(3).max((y / 2).abs_diff(3));
                    let pixel = lit(8 + 2 * left + x, top + 2 * up + y);
                    assert_eq!(pixel, ring == 2, "a corner mark of the QR code");
                }
            }
        } else {
            b.wait("Enter: back", 10);
            assert_eq!(b.ours().unwrap().rows.concat().replace(' ', ""), expected);
        }
        b.picture(&format!("receive-{purpose}-qr"));
        println!("QR {purpose}: {expected}");
        b.press("enter");
        check(b, 2147483647);
        b.press("cancel");
        b.wait("Wallet 1ddb040f", 10);
        something_secret(b, "after leaving receiving");
        assert!(secrets_in(b)
            .iter()
            .all(|found| !found.contains("receiving")));
        assert!(stack_used(b) < 64 << 10);
        println!("receiving stack: {} bytes", stack_used(b));
        enter(b);
        check(b, 0);
        b.d.wallet_mut().power_cycle().expect("off and on");
        b.wait("For test coins only", 60);
        nothing_secret(b, "after losing power while receiving");
    }
}

/// So large that writing it takes many blocks.
fn twelve_coins() -> Vec<u8> {
    let coins: Vec<_> = (0..12).map(|i| (at(false, i), 40_000_000)).collect();
    psbt(&coins, &[(479_990_000, shop())])
}

/// From the wallet to the menu behind the signature, with one file on the card.
pub(crate) fn signed(b: &mut Bench) {
    review_from_card(b);
    sign_review(b);
}

fn review_from_card(b: &mut Bench) {
    b.press("enter");
    b.wait("Which file?", 60);
    b.press("enter");
    b.wait("Output 1", 60);
}

fn sign_review(b: &mut Bench) {
    let (legend, approve) = match b.model {
        Model::Q => ("Y: sign", "y"),
        Model::Mk4 => ("3 sign", "3"),
    };
    for _ in 0..1024 {
        if b.says(legend) {
            break;
        }
        b.press("enter");
        b.settle();
    }
    assert!(b.says(legend), "the last review page does not come");
    if matches!(b.model, Model::Mk4) {
        mk4_ok_does_nothing(b);
    }
    b.press(approve);
    b.wait("Save to the card", 60);
}

pub(crate) fn mk4_ok_does_nothing(b: &mut Bench) {
    b.settle();
    let page = b.ours().expect("the confirmation page");
    let files = b.names();
    for _ in 0..30 {
        b.press("enter");
        b.settle();
        assert_eq!(b.ours().as_ref(), Some(&page), "OK left {}", page.title);
    }
    assert_eq!(b.names(), files, "OK wrote to the card");
}

/// The device goes dark, has nothing secret, and stays off with the watchdog running. The way into this
/// is up to the caller.
pub(crate) fn switched_off(b: &mut Bench, cable: bool, how: impl Fn(&mut Bench)) {
    if matches!(b.model, Model::Q) {
        b.d.wallet_mut().external_power(cable).expect("the power");
    }
    let resets = watch::RESETS.load(Ordering::Relaxed);
    how(b);
    if matches!(b.model, Model::Mk4) {
        b.wait("Unplug USB to cut", 10);
        b.press("enter");
    }
    if !cable {
        // The boot program shows a page of its own and cuts the power. The emulator goes on without it.
        b.wait_for("the end of the power", 3, |b| b.power_cut());
        nothing_secret(b, "switched off on batteries");
        return;
    }
    b.wait_for("a dark display", 10, |b| {
        b.d.frame().rgba.chunks(4).all(|p| p[..3] == [0; 3])
    });
    b.run(500);
    nothing_secret(b, "switched off on a cable");
    // Not only the secrets are gone. All is zero but the last of the stack, which the program still uses.
    let used = |from, len| {
        let bytes = roads::flash(b, from, len);
        bytes.iter().filter(|byte| **byte != 0).count()
    };
    let left = used(0x2000_0000, 0xfc00) + used(0x2001_0000, 0x8e000);
    assert_eq!(left, 0, "bytes left in the inner memory");
    // Longer than the watchdog waits.
    b.run(12_000);
    let dark = b.d.frame().rgba.chunks(4).all(|p| p[..3] == [0; 3]);
    let resets = watch::RESETS.load(Ordering::Relaxed) - resets;
    assert!(dark && resets == 0, "it does not stay off");
    println!("switched off on a cable: it stays off for 12 s");
}

/// S8: the way back from every place, by a start with Cancel, after a crash and after a hang.
pub fn mistakes(b: &mut Bench, files: &Files, official: &[u8], what: &str) {
    let (place, end) = what.split_once('-').expect("a place and an end");
    b.load(&files.state(if place == "typing" {
        "signer"
    } else {
        "wallet"
    }));
    b.card(0, &[("a.psbt", &twelve_coins())]);
    match place {
        "typing" => {
            b.press("enter");
            b.wait("Type the words", 10);
            b.press("enter");
            b.keys(if matches!(b.model, Model::Mk4) {
                "5342"
            } else {
                "lega"
            });
        }
        "reviewing" => {
            b.press("enter");
            b.wait("Which file?", 60);
            b.press("enter");
            b.wait("Output 1", 60);
        }
        "signing" | "writing" => {
            signed(b);
            if place == "writing" {
                // Some blocks are on the card, and others are not.
                let written = |_: &Bench| watch::CARD_WRITTEN.load(Ordering::Relaxed);
                let before = written(b);
                b.d.hold(b.key_name("enter")).expect("a key");
                for _ in 0..30_000 {
                    if written(b) > before {
                        break;
                    }
                    b.run(1);
                }
                assert!(written(b) > before, "no block reached the card");
                println!("{} bytes are written", written(b) - before);
                assert!(
                    b.says("Writing to the card") && !b.names().contains(&"a-signed.psbt".into())
                );
            }
        }
        "scanning" => {
            menu(b, "Sign from QR codes");
            b.wait("Scan the QR codes", 60);
        }
        _ => panic!("no place {place}"),
    }
    b.picture(place);
    let resets = watch::RESETS.load(Ordering::Relaxed);
    match end {
        "cancel" | "power" => {
            b.d.wallet_mut().power_cycle().expect("off and on");
            b.held("cancel", "Here you install another", 60);
        }
        "crash" | "hang" | "panic" => {
            if end == "panic" {
                let image = files.images.join("signer.elf");
                let symbols = std::process::Command::new("arm-none-eabi-nm")
                    .arg(image)
                    .output()
                    .expect("the signer's symbols");
                assert!(symbols.status.success());
                let symbols = std::str::from_utf8(&symbols.stdout).unwrap();
                let line = symbols
                    .lines()
                    .find(|line| line.ends_with("rust_begin_unwind"))
                    .expect("the panic handler");
                let address =
                    u32::from_str_radix(line.split_whitespace().next().unwrap(), 16).unwrap();
                println!("invoke the signer's panic handler at {address:#x}");
                b.d.wallet().core().expect("the processor").set_pc(address);
            } else {
                b.goto(if end == "crash" { NOWHERE } else { FOREVER });
            }
            b.wait_for("the updater", 60, |b| b.says("stopped by a mistake"));
            assert_eq!(watch::RESETS.load(Ordering::Relaxed), resets + 1);
        }
        _ => panic!("no end {end}"),
    }
    if place == "writing" {
        b.d.release(b.key_name("enter")).expect("a key");
        b.run(100);
        let welcome = if matches!(end, "cancel" | "power") {
            "Here you install another"
        } else {
            "stopped by a mistake"
        };
        assert!(b.says(welcome), "Enter was taken for a press");
    }
    nothing_secret(b, "the updater after that");
    b.picture("updater");
    b.card(0, &[("firmware.dfu", official)]);
    b.press("enter");
    b.wait("File 1 of 1", 60);
    roads::back_by_card(b, official);
}

/// There is no program at the first place. At the second one the program waits for a reset, without an end.
pub(crate) const NOWHERE: &[u8] = &[];
const FOREVER: &[u8] = &[0x10, 0xbf, 0xfd, 0xe7];

/// S7: the card is pulled out, or the power fails, while the signed file is written. Every other file must
/// stay, and the new one is there as a whole or not at all.
pub fn card_cuts(b: &mut Bench, files: &Files, power: bool) {
    b.load(&files.state("wallet"));
    let old: [(&str, Vec<u8>); 3] = [
        ("a.psbt", twelve_coins()),
        (
            "a much longer name than eight letters.txt",
            vec![0x5a; 70_000],
        ),
        ("OLD.BIN", (0..3000).map(|i| (i * 7) as u8).collect()),
    ];
    let list: Vec<_> = old.iter().map(|(n, f)| (*n, &f[..])).collect();
    b.card(0, &list);
    signed(b);
    let state = b.d.save_state().expect("a state");
    let start = |b: &mut Bench, lasts: u64, spoils: u64| {
        b.d.load_state(&state).expect("the state");
        watch::CARD_WRITTEN.store(0, Ordering::Relaxed);
        watch::CARD_LASTS.store(lasts, Ordering::Relaxed);
        watch::CARD_SPOILS.store(spoils, Ordering::Relaxed);
        b.press("enter");
    };
    const NEVER: u64 = u64::MAX;
    let answer = |b: &mut Bench| {
        b.wait_for("a word about it", 30, |b| {
            !b.says("Writing to the card") && !b.says("Save to the card")
        });
    };
    // Once in peace, to learn how much it writes.
    start(b, NEVER, NEVER);
    b.wait("Saved", 60);
    let signed = b.saved("a-signed.psbt");
    let blocks = watch::CARD_WRITTEN.load(Ordering::Relaxed) / 512;
    println!(
        "{} bytes in the new file, {blocks} blocks written",
        signed.len()
    );
    if !power {
        // The card keeps one byte wrong. Only reading it back can tell.
        start(b, NEVER, 700);
        answer(b);
        assert!(!b.says("Saved"), "nobody has read it back");
        assert!(b.d.wallet().card(0).is_some_and(|now| {
            let names = wltemu::fat::list(&now, "/").expect("a list");
            names.iter().all(|file| file.name != "a-signed.psbt")
        }));
    }
    // Before the first block, behind some of the content, in the middle of one, behind each of the last
    // eight, and after all.
    let early = blocks - 8;
    let mut points = vec![0, 256];
    points.extend(
        (1..early)
            .step_by(early.div_ceil(4) as usize)
            .map(|n| n * 512),
    );
    points.extend((early..=blocks).map(|n| n * 512));
    points.push(NEVER);
    let (mut there, mut not) = (0, 0);
    for (point, lasts) in points.iter().enumerate() {
        start(b, *lasts, NEVER);
        if *lasts == NEVER {
            b.wait("Saved", 60);
        } else {
            b.wait_for("the last block", 30, |_| {
                watch::CARD_WRITTEN.load(Ordering::Relaxed) >= *lasts
            });
        }
        let blocks = watch::CARD_WRITTEN.load(Ordering::Relaxed) as f32 / 512.0;
        let card = b.d.wallet_mut().eject_card(0).expect("the card");
        watch::CARD_LASTS.store(NEVER, Ordering::Relaxed);
        if power {
            b.d.wallet_mut().power_cycle().expect("off and on");
        }
        let names: Vec<_> = wltemu::fat::list(&card, "/").expect("a list");
        for (name, bytes) in &old {
            let now = wltemu::fat::read(&card, name).expect("an old file");
            assert!(now == *bytes, "point {point}: {name} has changed");
        }
        let new = names.iter().find(|file| file.name == "a-signed.psbt");
        assert_eq!(names.len(), old.len() + new.is_some() as usize, "{names:?}");
        if new.is_some() {
            let now = wltemu::fat::read(&card, "a-signed.psbt").expect("the new file");
            assert!(now == signed, "point {point}: half a signed file");
            there += 1;
        } else {
            not += 1;
        }
        if !power {
            // The device says so, and writes to the same card when it is back.
            answer(b);
            let said = b.ours().expect("a page");
            println!(
                "point {point}: {blocks} blocks, {:?}: {}",
                said.title,
                said.rows.join(" ").trim()
            );
            if said.title == "Saved" {
                assert!(new.is_some(), "point {point}: nothing is saved");
                continue;
            }
            b.press("enter");
            b.wait("Save to the card", 60);
            b.d.wallet_mut().insert_card(0, &card).expect("the card in");
            b.press("enter");
            b.wait("Saved", 60);
            let again = if new.is_some() {
                "a-signed-2.psbt"
            } else {
                "a-signed.psbt"
            };
            assert!(b.saved(again) == signed, "point {point}: the second time");
        } else {
            println!(
                "point {point}: {blocks} blocks, the new file is {}",
                if new.is_some() { "whole" } else { "not there" }
            );
        }
    }
    println!(
        "{} points: the new file was there {there} times and not {not} times",
        points.len()
    );
    assert!(there > 0 && not > 0, "all points on one side");
}

/// S9: many payments one after the other, without a new start.
pub fn many(b: &mut Bench, files: &Files, count: usize) {
    const TOGETHER: usize = 20;
    b.load(&files.state("wallet"));
    let mut dice = 0x2545_f491_4f6c_dd1d_u64;
    let mut roll = |n: u64| {
        dice ^= dice << 13;
        dice ^= dice >> 7;
        dice ^= dice << 17;
        dice % n
    };
    println!("{} of the stack used before", stack_used(b));
    let (approve, done) = match b.model {
        Model::Q => ("y", "down 2"),
        Model::Mk4 => ("3", "down"),
    };
    let mut used = vec![];
    for round in 0..count.div_ceil(TOGETHER) {
        let mut scene = Scene {
            files: vec![],
            script: String::new(),
            locked: false,
        };
        for i in 0..TOGETHER.min(count - round * TOGETHER) {
            let inputs = 1 + roll(4);
            let coins: Vec<_> = (0..inputs)
                .map(|i| {
                    (
                        at(roll(2) == 1, (100 * i + roll(100)) as u32),
                        1_000_000 + roll(1 << 32),
                    )
                })
                .collect();
            let all: u64 = coins.iter().map(|(_, amount)| amount).sum();
            let paid = 1000 + roll(all - 100_000);
            let mut outputs = vec![(paid, shop())];
            if roll(4) != 0 {
                outputs.push((all - paid - 5000, To::Own(at(true, roll(1000) as u32))));
            }
            let file = psbt(&coins, &outputs);
            let next = crate::common::pages(&file).len() - 1;
            // Now and then it is taken back, or approved too early.
            let end = match roll(8) {
                0 => "cancel\nenter\n".into(),
                1 => format!(
                    "left\ntype {approve}\nright\ntype {approve}\nenter\nenter\n{done}\nenter\n"
                ),
                _ => format!("type {approve}\nenter\nenter\n{done}\nenter\n"),
            };
            scene.files.push((format!("{i:02}.psbt"), file));
            // The signed files are in the list too, behind the one that they belong to.
            scene.script += &format!("enter\ndown @{i}\nenter\nenter {next}\n{end}");
        }
        let names: Vec<_> = scene.files.iter().map(|(name, _)| name.clone()).collect();
        scene.script = places(&scene.script, &names, &format!("type {approve}"));
        twin::play(b, &format!("round {round}"), &scene);
        used.push(stack_used(b));
    }
    println!("{count} payments, stack used after each round: {used:?}");
    // What a path needs, it needs again. A little more may come with a file of another kind.
    assert!(
        used[used.len() - 1] <= used[used.len() / 2],
        "the stack grows"
    );
}

/// Puts the row of each file into a script that has `@NUMBER` for it.
fn places(script: &str, names: &[String], approve: &str) -> String {
    let mut list = names.to_vec();
    let mut out = String::new();
    let mut current = 0;
    for line in script.lines() {
        if let Some(number) = line.strip_prefix("down @") {
            current = number.parse().unwrap();
            list.sort();
            let row = list
                .iter()
                .position(|name| *name == names[current])
                .unwrap();
            if row > 0 {
                out += &format!("down {row}\n");
            }
        } else {
            out += &format!("{line}\n");
            if line == approve && !list.contains(&names[current].replace(".psbt", "-signed.psbt")) {
                list.push(names[current].replace(".psbt", "-signed.psbt"));
            }
        }
    }
    out
}

/// How deep the stack was ever used: below that it is as empty as the start has left it. The part near
/// the top is wiped after each use of a secret, so this is the depth below that.
pub(crate) fn stack_used(b: &Bench) -> usize {
    let stack = roads::flash(b, 0x2000_0000, 64 << 10);
    stack.len()
        - stack
            .iter()
            .position(|byte| *byte != 0)
            .unwrap_or(stack.len())
}

/// Item 7: the generator says that it does not work. The signer signs the same, and says nothing.
pub fn no_noise(b: &mut Bench, files: &Files) {
    watch::NOISE_FAILS.store(true, Ordering::Relaxed);
    b.load(&files.state("signer"));
    b.d.wallet_mut().power_cycle().expect("off and on");
    b.wait("For test coins only", 60);
    b.unlock();
    b.save(&files.state("wallet-no-noise"));
    twin::play(b, "journey", &scene("journey"));
    // Its words are bad, but there are some, and the boot program takes them.
    b.load(&files.state("wallet-no-noise"));
    switched_off(b, false, |b| menu(b, "Switch off"));
    b.load(&files.state("wallet-no-noise"));
    stays_on(b, |b| menu(b, "Switch off"));
}

/// How long somebody waits, from the key to the page, in milliseconds and in cycles of the core. The
/// emulated core reads the flash without waiting, as the real one does as long as its cache helps.
pub fn times(b: &mut Bench, files: &Files, case: &str) {
    let measure = |b: &mut Bench, what: &str, key: &str, page: &str| {
        let cycles = |b: &Bench| b.d.wallet().core().expect("a core").cycles();
        let key = b.key_name(key);
        let before = (b.d.now_ns(), cycles(b));
        b.d.hold(key).expect("a key");
        while !b.says(page) {
            b.run(5);
            assert!(b.d.now_ns() < before.0 + 120_000 * MS, "no {page}");
        }
        println!(
            "time {what}: {} ms, {} million cycles",
            (b.d.now_ns() - before.0) / MS,
            (cycles(b) - before.1) / 1_000_000
        );
        b.d.release(key).expect("a key");
        b.run(200);
    };
    let mut cases = Vec::new();
    let tap = match case {
        "" | "fields" => None,
        n => Some(n.parse().expect("input count")),
    };
    if case == "fields" {
        cases.push(("v2 fields".into(), crate::common::full_of_fields_v2()));
    } else if let Some(n) = tap {
        assert!([1, 20, MAX_INPUTS].contains(&n));
        cases.push((format!("{n} Taproot inputs"), crate::common::tap_payment(n)));
    } else {
        b.load(&files.state("signer"));
        b.unlock_but_for_enter();
        if matches!(b.model, Model::Mk4) {
            b.press("0");
            b.wait("Passphrase: 6", 10);
        }
        measure(b, "making the keys", "enter", "Wallet 1ddb040f");
        cases.push(("fields".into(), crate::common::full_of_fields()));
        // The last one is as large as a file for this device can be.
        for (inputs, outputs, others) in [
            (2, 2, 0),
            (20, 2, 0),
            (MAX_INPUTS, 2, 0),
            (MAX_INPUTS, MAX_OUTPUTS, 0),
            (5, 2, 1000),
        ] {
            let coins: Vec<_> = (0..inputs as u32)
                .map(|i| (at(i % 2 == 1, i), 10_000_000))
                .collect();
            let paid = 9_000_000 / outputs as u64;
            let mut to: Vec<_> = (1..outputs as u32).map(|_| (paid, shop())).collect();
            to.push((paid, To::Own(at(true, 9))));
            let file = psbt_among(others, &coins, &to);
            cases.push((format!("{inputs} inputs, {outputs} outputs"), file));
        }
    }
    for (name, file) in cases {
        let what = format!("{name}, {} bytes", file.len());
        b.load(&files.state("wallet"));
        b.card(0, &[("a.psbt", &file)]);
        b.press("enter");
        b.wait("Which file?", 60);
        measure(
            b,
            &format!("reading and checking {what}"),
            "enter",
            "Output 1 of",
        );
        let (legend, approve) = match b.model {
            Model::Q => ("Y: sign", "y"),
            Model::Mk4 => ("3 sign", "3"),
        };
        for _ in 0..1024 {
            if b.says(legend) {
                break;
            }
            b.press("enter");
        }
        assert!(b.says(legend), "the last review page does not come");
        measure(b, &format!("signing {what}"), approve, "Save to the card");
        println!("stack after signing {what}: {} bytes", stack_used(b));
        if tap == Some(MAX_INPUTS) && matches!(b.model, Model::Q) {
            b.press("down");
            b.d.hold("enter").expect("Enter");
            b.run(40);
            b.d.release("enter").expect("Enter");
            let (mut frame, mut since, mut changed, mut part) = (0, 0, 0, None);
            let mut spans = Vec::new();
            // Read the first four complete frames, starting with the one after signing.
            for ms in (50..6000).step_by(10) {
                b.run(10);
                let pixels = b.d.frame_hash();
                if pixels != frame {
                    if part == Some(spans.len() + 1) {
                        spans.push((since - changed, ms - since));
                        changed = ms;
                    }
                    (frame, since, part) = (pixels, ms, None);
                } else if ms - since == 20 {
                    part = b
                        .ours()
                        .filter(|page| {
                            page.title == oxivault_signer_simulator::QR_CODE
                                && page.rows[3].parse::<usize>().is_ok_and(|total| total > 12)
                                && page.keys == "ends"
                        })
                        .and_then(|page| page.rows[1].parse().ok());
                    if part == Some(5) && spans.len() == 4 {
                        break;
                    }
                }
            }
            println!("Version 23 QR first four parts (until whole, still), ms: {spans:?}");
            // The old key counter could already be partway to its first tick.
            let minimum = [800, 930, 930, 930];
            assert!(
                spans.len() == minimum.len()
                    && spans
                        .iter()
                        .zip(minimum)
                        .all(|(&(_, still), min)| still >= min),
                "A large QR part did not stay"
            );
            b.press("enter");
            b.wait("Save to the card", 10);
        }
        measure(b, &format!("saving {what}"), "enter", "Saved");
        // Counted from the start of this case.
        let hungry = watch::HUNGRY.load(Ordering::Relaxed) / 32;
        println!("time without food for the watchdog: {hungry} ms at most, of 4000");
        assert!(hungry < 2000, "too near to a new start");
    }
}

/// S3: a scanner that somebody has set to another speed, one that needs its time, texts that break off or
/// are too long, and one that comes slowly.
pub fn scanner(b: &mut Bench, files: &Files) {
    let part = scenes::codes(&payment()).remove(0);
    let open = |b: &mut Bench| {
        b.load(&files.state("wallet"));
        menu(b, "Sign from QR codes");
    };
    let reads = |b: &mut Bench| {
        b.wait("Hold the scanner to", 30);
        b.scanner().show(&part);
        b.wait("Parts read:", 10);
    };
    for speed in [57_600, 115_200, 38_400, 19_200] {
        b.load(&files.state("wallet"));
        b.scanner().boot_at(speed);
        menu(b, "Sign from QR codes");
        reads(b);
        println!("a scanner at {speed} is found");
    }
    b.scanner().boot_at(9600);

    b.load(&files.state("wallet"));
    b.scanner().mute(true);
    menu(b, "Sign from QR codes");
    b.wait("Waking the scanner", 5);
    b.picture("waking");
    b.run(1800);
    b.scanner().mute(false);
    reads(b);
    println!("a scanner that needs 1.8 s is found");

    let unreadable: [(&str, Vec<u8>); 4] = [
        ("breaks off", part[..150].to_vec()),
        ("is too long", [&[b'A'; 4297][..], b"\r\n"].concat()),
        (
            "has a byte that is no letter",
            [&part[..20], &[0xff], &part[20..], b"\r\n"].concat(),
        ),
        (
            "begins in its middle",
            [&[0x80, 0x01][..], &part[100..], b"\r\n"].concat(),
        ),
    ];
    open(b);
    reads(b);
    for (what, bytes) in &unreadable {
        b.scanner().say(bytes);
        b.wait("That was not readable", 10);
        assert!(b.says("1 of "), "a part got lost");
        println!("not taken: a text that {what}");
        b.scanner().show(&part);
        b.wait("Hold the scanner to", 10);
    }
    // The longest that a QR code can have is a text like any other, but no part of a file.
    b.scanner().say(&[&[b'A'; 4296][..], b"\r\n"].concat());
    b.wait("This QR code is not a part", 10);
    b.press("enter");
    b.wait("Sign from QR codes", 10);

    // 20 letters, a break of 50 ms, and so on.
    open(b);
    b.wait("Hold the scanner to", 30);
    for piece in part.chunks(20) {
        b.scanner().say(piece);
        b.run(50);
    }
    b.scanner().say(b"\r\n");
    b.wait("Parts read:", 10);
    assert!(!b.says("not readable"));
    println!("a text that comes slowly is whole");
    b.press("cancel");
    b.wait("Sign from QR codes", 10);
    b.run(500);
    assert_eq!(
        b.scanner().doing(),
        (false, true),
        "the scanner does not sleep"
    );
    println!("the scanner sleeps after that");
}

pub fn scanner_memory(b: &mut Bench, files: &Files) {
    let text = scenes::codes(&payment()).remove(0);
    let contains = |b: &Bench| {
        memories(b)
            .iter()
            .any(|(_, _, bytes)| bytes.windows(40).any(|part| part == &text[..40]))
    };
    for exit in ["Cancel", "Locked"] {
        b.load(&files.state("wallet"));
        menu(b, "Sign from QR codes");
        b.wait("Hold the scanner to", 30);
        b.scanner().show(&text);
        b.wait("Parts read:", 10);
        assert!(contains(b), "the search cannot find the scanned text");
        if exit == "Locked" {
            b.wait("Locked", 310);
        } else {
            b.press("cancel");
            b.wait("Sign from QR codes", 10);
        }
        // Somebody may have shown a code of seed words.
        assert!(!contains(b), "scanned text remains after {exit}");
    }
}

pub fn scanner_quiet(b: &mut Bench, files: &Files) {
    b.load(&files.state("wallet"));
    menu(b, "Sign from QR codes");
    let cycles = |b: &Bench| b.d.wallet().core().expect("a core").cycles();
    let began = cycles(b);
    b.wait("Hold the scanner to", 30);
    let noise = [0xff, b'\r'].repeat(8);
    // Near the deadline, keep the line busy even during scanner shutdown.
    let busy = [0xff, b'\r'].repeat(56);
    b.scanner().say(&noise);
    b.wait("That was not readable", 10);
    // At 57,600 bits per second, 112 bytes fit in each 20 ms slice.
    for seconds in 1..=310 {
        let traffic = if seconds < 295 { &noise } else { &busy };
        for _ in 0..50 {
            b.scanner().say(traffic);
            b.run(20);
        }
        if b.says("Locked") {
            let core_ms = (cycles(b) - began) / 120_000;
            println!(
                "Locked after {seconds} s of scanner noise, {core_ms} ms on the core clock after opening the scanner"
            );
            assert!(
                (295_000..=304_000).contains(&core_ms),
                "Locked outside the five-minute window"
            );
            nothing_secret(b, "after scanner noise");
            return;
        }
    }
    panic!("The Q did not lock after five minutes of scanner noise");
}

/// A card that takes its time for many of its blocks, though less than the 250 ms that it has, so that one
/// piece of work is longer than a turn of the cycle counter. The lock must still come five minutes after
/// the key that started it.
pub fn slow_card(b: &mut Bench, files: &Files) {
    const LATE: u64 = 240;
    b.load(&files.state("wallet"));
    // A folder of 4000 blocks in which every file was removed.
    let mut card = wltemu::fat::format(32 << 20, "CARD").expect("a card");
    let half = |at: usize| u16::from_le_bytes([card[at], card[at + 1]]) as usize;
    let volume = half(446 + 8) * 512;
    let tables = card[volume + 16] as usize * half(volume + 22);
    let folder = volume + (half(volume + 14) + tables) * 512;
    card[volume + 17..][..2].copy_from_slice(&(4000u16 * 16).to_le_bytes());
    card[folder..][..4000 * 512].fill(0xe5);
    b.d.wallet_mut().insert_card(0, &card).expect("a card");

    let regs = |b: &Bench| b.d.wallet().core().expect("a core").regs();
    let set_regs = |b: &Bench, regs| b.d.wallet().core().expect("a core").set_regs(regs);
    let cycles = |b: &Bench| b.d.wallet().core().expect("a core").cycles();
    // The emulated card is always fast. To the program it is the same if the processor stands still, here
    // in an endless loop, while the card's controller waits for a block.
    let here = regs(b);
    b.goto(FOREVER);
    let mut still = regs(b);
    still.xpsr = 1 << 24;
    set_regs(b, here);
    let began = cycles(b);
    let since = |b: &Bench| (cycles(b) - began) / 120_000;
    b.d.hold(b.key_name("enter")).expect("a key");
    let (mut blocks, mut last) = (0, vec![]);
    while since(b) < 45_000 {
        // SDMMC_ARG, which is the block, and bit 12 of SDMMC_STA: the data path is active.
        let block = roads::flash(b, 0x5006_2408, 4);
        if block != last && roads::flash(b, 0x5006_2434, 4)[1] >> 4 & 1 == 1 {
            let goes_on = regs(b);
            set_regs(b, still);
            b.run(LATE);
            set_regs(b, goes_on);
            (blocks, last) = (blocks + 1, block);
        }
        b.d.run(MS / 20).expect("the emulator");
    }
    b.d.release(b.key_name("enter")).expect("a key");
    assert!(b.says("Looking at the card"), "the work ended too early");
    b.wait_gone("Looking at the card", 5);
    println!("{blocks} late blocks in {} ms", since(b));
    b.run(299_000 - since(b));
    assert!(!b.says("Locked"), "locked before five minutes");
    b.wait("Locked", 4);
    println!("locked {} ms after the key", since(b));
}

/// The harness on trial again: an image with a fault in what the signer does with the hardware, from
/// `../../scripts/spoiled.py`, on a unit that was never without it.
pub fn spoiled(files: &Files, out: &Path, what: &str) {
    let image = files.images.join(format!("spoiled-{what}.dfu"));
    let says = match what {
        "page" => "does not come",
        "twice" => "for \"Wallet 1ddb040f\"",
        "over" => "-signed-2.psbt",
        "outer" => "the outer memory is used",
        "dark" => "bytes left in the inner memory",
        "busy" => "for \"the updater\"",
        "unread" => "nobody has read it back",
        "order" => "the new file: ",
        "garbled" => "does not come",
        "scanner-quiet" => "did not lock after five minutes",
        "slow" => "for \"Locked\"",
        "speed" => "for \"Hold the scanner to\"",
        "silent" => "does not come",
        "noise" => "for \"For test coins only\"",
        "power" => "for \"the end of the power\"",
        "stack" => "more than the wallet needs",
        _ => panic!("no fault {what}"),
    };
    std::fs::create_dir_all(out).expect("a folder");
    let unit = out.join("unit.dfu");
    roads::unit(&files.factory, &image, &unit);
    let mine = Files {
        model: files.model,
        factory: unit.clone(),
        official: files.official.clone(),
        images: files.images.clone(),
        states: out.to_path_buf(),
    };
    let mut b = Bench::new(&unit, out);
    roads::seen(what, says, || {
        if what == "busy" {
            b.wait_for("the updater", 60, |b| b.says("stopped by a mistake"));
            return;
        }
        b.wait("For test coins only", 60);
        b.save(&mine.state("signer"));
        if what == "noise" {
            return no_noise(&mut b, &mine);
        }
        b.unlock();
        b.save(&mine.state("wallet"));
        match what {
            "page" => scenes(&mut b, &mine, "no-file"),
            "over" => scenes(&mut b, &mine, "files"),
            "outer" => scenes(&mut b, &mine, "cancelled"),
            "garbled" | "silent" => scenes(&mut b, &mine, "bad-scanner"),
            "scanner-quiet" => scanner_quiet(&mut b, &mine),
            "slow" => slow_card(&mut b, &mine),
            "speed" => scanner(&mut b, &mine),
            "dark" | "power" | "stack" => secrets(&mut b, &mine),
            "unread" => card_cuts(&mut b, &mine, false),
            "order" => card_cuts(&mut b, &mine, true),
            _ => {}
        }
    });
}

/// Registers a shared wallet, checks replay and cancellation, and signs both PSBT variants.
pub fn shared_wallets(b: &mut Bench, files: &Files, fixtures: &Path) {
    let read =
        |name: &str| std::fs::read(fixtures.join(name)).unwrap_or_else(|e| panic!("{name}: {e}"));
    let text = read("list.wallet");
    let mk4 = matches!(b.model, Model::Mk4);
    let approval = if mk4 { "3 approve" } else { "Y: approve" };
    let approve = if mk4 { "3" } else { "y" };
    let unanimous = read("all-required.wallet");
    let open = |b: &mut Bench, name: &str, bytes: &[u8]| {
        b.card(0, &[(name, bytes)]);
        b.wait("Wallet ", 60);
        menu(b, "Shared wallets");
        b.wait("Open from the card", 10);
        b.press("enter");
        b.wait("Which file?", 10);
        b.press("enter");
    };
    let list_pages = |b: &mut Bench, pages: usize, capture: bool| {
        for i in 0..pages {
            b.settle();
            if capture {
                b.picture(&format!("list-{i:02}"));
            }
            b.press("enter");
        }
    };

    let listed = Secrets::list(
        std::str::from_utf8(&text).unwrap(),
        std::str::from_utf8(&read("address.txt")).unwrap(),
    );
    let list_wiped = |b: &Bench, when: &str| {
        let mut found = found_in(b, &listed);
        // The user's own copy.
        found.retain(|hit| !hit.contains(" in the card, "));
        assert!(found.is_empty(), "{when}: the list stays: {found:#?}");
    };
    // The single-key wallet is still open, so its master may stay.
    let closed = |b: &Bench, when: &str| {
        list_wiped(b, when);
        let found = secrets_in(b);
        assert!(
            found
                .iter()
                .all(|hit| hit.starts_with("a private key in the inner memory")
                    || hit.starts_with("a chain code in the inner memory")),
            "{when}: {found:#?}"
        );
        println!("only the open wallet's master stays: {when}");
    };
    // A redraw can miss the key. Cancel also leaves the output menu alone.
    let leave_codes = |b: &mut Bench| {
        for _ in 0..8 {
            b.press("cancel");
            b.settle();
            if b.says("Save to the card") {
                break;
            }
        }
        b.wait("Save to the card", 10);
    };

    // Threshold, three pages per signer, the unanimity warning and the final question.
    b.load(&files.state("wallet"));
    b.card(0, &[("all-required.wallet", &unanimous)]);
    menu(b, "Shared wallets");
    for at in 0..12 {
        b.wait("Open from the card", 10);
        b.press("enter");
        b.wait("Which file?", 10);
        b.press("enter");
        b.wait("3 of 3", 60);
        list_pages(b, at, false);
        if at == 10 {
            b.picture("all-signers-required");
        }
        b.press("cancel");
        b.wait("Open from the card", 10);
        assert_eq!(b.names(), ["all-required.wallet"]);
    }

    b.load(&files.state("wallet"));
    open(b, "wrong-key.wallet", &read("wrong-key.wallet"));
    b.wait("Refused", 60);
    b.picture("wrong-signer-key");

    b.load(&files.state("wallet"));
    b.blank_card(0);
    menu(b, "Shared wallets");
    if !mk4 {
        b.wait("Open from a QR code", 10);
        b.picture("shared-wallets");
        menu(b, "Open from a QR code");
        b.wait("Scan the QR codes", 60);
        b.picture("scan-wallet");
        b.scanner().show(&text);
        b.wait("2 of 3", 60);
        b.picture("qr-wallet");
        b.press("cancel");
        b.wait("Open from the card", 10);
    }

    menu(b, "Export this key");
    b.wait("Shared wallet account", 10);
    b.picture("coordinator-account");
    b.press("enter");
    b.wait("Save to the card", 60);
    b.picture("coordinator-key");
    b.press("enter");
    b.wait("Saved", 60);
    let key = b.saved("shared-1ddb040f-0.txt");
    let body = std::str::from_utf8(&text).unwrap();
    let own = body.find('[').unwrap();
    let end = body[own..].find("/<0;1>/*").unwrap();
    assert_eq!(key, body.as_bytes()[own..own + end]);
    b.press("enter");
    if !mk4 {
        menu(b, "Show as QR codes");
        b.wait_for("coordinator QR code", 30, |b| {
            b.ours()
                .is_some_and(|page| page.title == oxivault_signer_simulator::QR_CODE)
        });
        b.picture("coordinator-qr");
        leave_codes(b);
    }
    menu(b, "Done");
    b.wait("Open from the card", 10);
    closed(b, "after exporting the coordinator key");

    // On without a new start, so that what the export left behind would still be there after closing.
    b.press("cancel");
    open(b, "list.wallet", &read("sparrow.wallet"));
    b.wait("2 of 3", 60);
    // The search itself on trial.
    let there = found_in(b, &listed);
    assert!(
        there.iter().any(|hit| hit.contains(" in the inner memory")),
        "{there:#?}"
    );
    list_pages(b, 10, true);
    b.wait(approval, 10);
    b.picture("approve-list");
    if mk4 {
        mk4_ok_does_nothing(b);
    }
    b.press(approve);
    b.wait("Save the approval", 10);
    b.picture("shared-wallet");
    b.press("enter");
    b.wait("Approval name", 10);
    b.text_keys("Test wallet");
    b.picture("approval-name");
    watch::CARD_WRITTEN.store(0, Ordering::Relaxed);
    watch::CARD_LASTS.store(1, Ordering::Relaxed);
    b.finish_characters();
    b.wait_for("the first write of the approval", 30, |_| {
        watch::CARD_WRITTEN.load(Ordering::Relaxed) >= 1
    });
    let cut_card = b.d.wallet_mut().eject_card(0).expect("the card");
    let cut_files = wltemu::fat::list(&cut_card, "/").expect("the cut card is readable");
    assert!(cut_files
        .iter()
        .all(|entry| !entry.name.ends_with(".approval")));
    watch::CARD_LASTS.store(u64::MAX, Ordering::Relaxed);
    b.wait("The card", 60);
    b.picture("approval-card-pulled");
    b.card(0, &[("list.wallet", &text)]);
    b.press("enter");
    b.wait("Save the approval", 10);
    b.press("enter");
    b.wait("Approval name", 10);
    b.text_keys("Test wallet");
    b.finish_characters();
    b.wait("Saved", 60);
    b.picture("approval-saved");
    b.press("enter");
    b.wait("Save the approval", 10);
    let file = b
        .names()
        .into_iter()
        .find(|name| name.ends_with(".approval"))
        .unwrap();
    let saved = b.saved(&file);
    b.keep("saved.approval", &saved);
    b.press("cancel");
    b.wait("Open from the card", 10);
    closed(b, "after saving the approval and closing");

    let code_at = 8 + usize::from(saved[7]);
    let mut renamed = saved.clone();
    renamed[8] ^= 1;
    let changed = [&saved[..code_at + 64], &read("changed.wallet")].concat();
    for (name, bytes, shown) in [
        ("renamed", renamed.as_slice(), "Approval code is wrong"),
        ("changed", changed.as_slice(), "Approval code is wrong"),
        ("cut", &saved[..code_at], "Refused"),
    ] {
        b.load(&files.state("wallet"));
        open(b, "test.approval", bytes);
        b.wait(shown, 60);
        b.picture(name);
        if name == "changed" {
            b.press("enter");
            b.wait("2 of 3", 60);
            b.press("cancel");
            b.wait("Open from the card", 10);
            list_wiped(b, "after a wrong approval");
        }
    }

    b.load(&files.state("signer"));
    b.unlock_but_for_enter();
    b.text_keys("x");
    b.finish_characters();
    open(b, "test.approval", &saved);
    b.wait("Approval code is wrong", 60);
    b.picture("another-passphrase");

    b.load(&files.state("wallet"));
    b.card(0, &[("payment.psbt", &read("first.psbt"))]);
    menu(b, "Sign a file");
    b.wait("Which file?", 10);
    b.press("enter");
    b.wait("Refused", 60);
    b.picture("shared-payment-without-wallet");

    b.load(&files.state("wallet"));
    open(b, "test.approval", &saved);
    b.wait("Saved approval", 60);
    if mk4 {
        mk4_ok_does_nothing(b);
    }
    b.press("cancel");
    b.wait("Open from the card", 10);

    for (from_card, name) in [
        (true, "first"),
        (true, "last"),
        (false, "first"),
        (false, "last"),
    ] {
        if mk4 && !from_card {
            continue;
        }
        b.load(&files.state("wallet"));
        open(b, "test.approval", &saved);
        b.wait("Saved approval", 60);
        b.picture("approval-confirmation");
        b.press(approve);
        b.wait("Save the approval", 10);
        menu(b, "Show an address");
        b.wait("Address 0", 60);
        let shown = b.ours().unwrap().rows[..4].concat().replace(' ', "");
        assert_eq!(shown.as_bytes(), read("address.txt"));
        b.picture("shared-address");
        b.press("cancel");
        b.wait("Save the approval", 10);
        let payment = read(&format!("{name}.psbt"));
        let started = b.d.now_ns();
        if from_card {
            b.card(0, &[("payment.psbt", &payment)]);
            menu(b, "Sign a file");
            b.wait("Which file?", 60);
            b.press("enter");
        } else {
            b.blank_card(0);
            menu(b, "Sign from QR codes");
            b.wait("Scan the QR codes", 60);
            for part in scenes::codes(&payment) {
                b.scanner().show(&part);
                b.run(500);
            }
        }
        b.wait("This device adds", 60);
        b.picture("shared-payment");
        sign_review(b);
        println!(
            "{name} by {}: {} ms, {} bytes of stack",
            if from_card { "card" } else { "QR" },
            (b.d.now_ns() - started) / MS,
            stack_used(b)
        );
        if !from_card {
            menu(b, "Show as QR codes");
            b.wait_for("signed QR codes", 30, |b| {
                b.ours()
                    .is_some_and(|page| page.title == oxivault_signer_simulator::QR_CODE)
            });
            let count: usize = b.ours().unwrap().rows[3].parse().unwrap();
            let mut parts = std::collections::BTreeSet::new();
            for _ in 0..count * 3 {
                let part: usize = b.ours().unwrap().rows[1].parse().unwrap();
                if parts.insert(part) {
                    b.picture(&format!("shared-{name}-code-{part}"));
                }
                if parts.len() == count {
                    break;
                }
                b.press("right");
                b.settle();
            }
            assert_eq!(parts.len(), count, "the signed QR sequence missed a part");
            leave_codes(b);
        }
        b.press("enter");
        b.wait("Saved", 60);
        let signed = b
            .names()
            .into_iter()
            .find(|name| name.ends_with("-signed.psbt"))
            .unwrap();
        assert_eq!(b.saved(&signed), read(&format!("{name}.signed")));
        if mk4 {
            b.keep(&format!("{name}-signed.psbt"), &b.saved(&signed));
        }
        b.press("enter");
        b.wait("Done", 10);
        menu(b, "Done");
        b.wait("Save the approval", 10);
        b.press("cancel");
        b.wait("Open from the card", 10);
        closed(b, "after signing and closing");
        b.press("cancel");
        b.wait("Wallet ", 10);
        menu(b, "Forget the words");
        b.wait("For test coins only", 10);
        nothing_secret(
            b,
            "after closing the shared wallet and forgetting the words",
        );
    }

    for exit in ["Forget the words", "Locked", "Update", "Switch off"] {
        b.load(&files.state("wallet"));
        open(b, "test.approval", &saved);
        b.wait("Saved approval", 60);
        b.press(approve);
        b.wait("Save the approval", 10);
        b.blank_card(0);
        match exit {
            "Locked" => b.wait("Locked", 310),
            "Update" => {
                menu(b, exit);
                b.wait("There is no firmware on this card", 60);
            }
            "Switch off" => switched_off(b, mk4, |b| menu(b, "Switch off")),
            _ => {
                menu(b, exit);
                b.wait("For test coins only", 10);
            }
        }
        nothing_secret(b, exit);
        list_wiped(b, exit);
    }
}
