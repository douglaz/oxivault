//! The journeys J1 to J6 of the specification: from the official firmware to ours, and back.
//!
//! All of them start from a unit that the official firmware has set up, with a PIN. The first, `there`,
//! has it install the trial image, goes on to the last question about the official one, and keeps states on
//! the way. The others go on from these, at the same time.

use crate::bench::{official_image, Bench};
use crate::factory::PIN;
use crate::signer;
use oxivault_signer_core::Model;
use oxivault_signer_image::{check_for, send, sum_again, wrong};
use rsemu_dev_stm32::watch;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;

/// Where the image is in the flash, and where the flash begins and ends.
const IMAGE: u64 = 0x0802_0000;
const FLASH: std::ops::Range<u64> = 0x0800_0000..0x0820_0000;

pub struct Files {
    pub model: Model,
    /// The official firmware for the soldering line. The emulator starts from it, and binds its saved
    /// states to it.
    pub factory: PathBuf,
    /// The official firmware as the vendor publishes it for users.
    pub official: PathBuf,
    /// Our images: trial.dfu and the others that `../../scripts/images.sh` makes.
    pub images: PathBuf,
    pub states: PathBuf,
}

impl Files {
    pub fn image(&self, name: &str) -> Vec<u8> {
        read(&self.images.join(format!("{name}.dfu")))
    }

    pub fn state(&self, name: &str) -> PathBuf {
        self.states.join(format!("{name}.state"))
    }

    fn replacement(&self) -> Vec<u8> {
        match self.model {
            Model::Q => self.image("signer"),
            Model::Mk4 => self.image("second-trial"),
        }
    }
}

fn read(file: &Path) -> Vec<u8> {
    std::fs::read(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()))
}

/// The image in a file, by the updater's own reading of it.
fn inside(file: &[u8], model: Model) -> Vec<u8> {
    check_for(file, model).ok().expect("a good file").1
}

pub fn matches_flash(b: &Bench, file: &[u8]) {
    let image = inside(file, b.model);
    let actual = flash(b, IMAGE, image.len());
    assert_eq!(actual.len(), image.len());
    if let Some(at) = actual.iter().zip(&image).position(|(a, b)| a != b) {
        panic!("flash differs from the file at image offset {at:#x}");
    }
    println!("the flash matches all {} bytes of the image", image.len());
}

pub fn run(name: &str, files: &Files, out: &Path) {
    if name == "fresh" {
        fresh(files, out);
        println!("ok {name}");
        return;
    }
    if let Some(what) = name
        .strip_prefix("fault-")
        .filter(|_| matches!(files.model, Model::Q))
    {
        signer::spoiled(files, out, what);
        println!("ok {name}");
        return;
    }
    let mut b = Bench::on(files.model, &files.factory, out);
    let official = official_image(files.model, &files.official);
    let (kind, rest) = name.split_once('-').unwrap_or((name, ""));
    let from = match kind {
        "there" | "hands" => "6-pin",
        "back" => "question",
        "cut" if !matches!(CUTS[number(rest)], Reading(_)) => "question",
        "usb" if rest == "queue" => "updater",
        "usb" | "refused" | "checkpoints" | "trial" => "trial",
        "pin" if rest == "usb" => "trial",
        "scenes" | "payments" | "secrets" | "quiet" | "way" | "pulled" | "dark" | "many"
        | "noise" | "scanner" | "times" | "receiving" | "dice" | "words" | "shared" | "slow" => {
            "signer"
        }
        _ => "updater",
    };
    b.load(&files.state(from));
    if from == "question" {
        // A state does not hold the card.
        b.card(0, &[("firmware.dfu", &official)]);
    }
    match (kind, rest) {
        ("there", "") => there(&mut b, files, &official),
        ("checkpoints", "") => checkpoints(&mut b, files, &official),
        ("trial", "") => mk4_trial(&mut b, false, Bench::picture),
        ("hands", "on") => hands_on(&mut b, files, &official),
        ("back", "") => {
            install(&mut b);
            official_again(&mut b, &official);
        }
        ("usb", "") => usb(&mut b, &official),
        ("usb", "queue") => usb_queue(&mut b),
        ("pin", "usb") => usb_pin_memory(&mut b, &files.image("signer")),
        ("pin", case) => pin_memory(&mut b, files, case),
        ("again", "") => {
            let replacement = files.replacement();
            insert(&mut b, &replacement);
            install_ours(&mut b, &replacement);
            open(&mut b, &files.image("trial"));
            install_ours(&mut b, &files.image("trial"));
            open(&mut b, &official);
            back_by_card(&mut b, &official);
        }
        ("broken", what) => broken(&mut b, &files.image(what), &official),
        ("fault", "pin-digit") => seen("pin-digit", "the PIN search missed a typed part", || {
            pin_memory(&mut b, files, "cancel-bad-search")
        }),
        ("fault", what) => crate::mk4::spoiled(&mut b, files, what),
        ("spoiled", what) => spoiled(&mut b, files, &official, what),
        ("cut", point) => cut(&mut b, files, &official, number(point)),
        ("wrong", "board") => wrong_board(&mut b, files),
        ("wrong", part) => wrong_files(&mut b, files, number(part)),
        ("refused", "") => refused(&mut b, files),
        ("off", "") => signer::off(&mut b, files),
        ("deep", "") => deep(&mut b),
        ("signer", "") if matches!(b.model, Model::Mk4) => {
            crate::mk4::first(&mut b, files, &official)
        }
        ("signer", "") => signer::first(&mut b, files, &official),
        ("scenes", names) => signer::scenes(&mut b, files, names),
        ("payments", folder) => signer::payments(&mut b, files, Path::new(folder), out),
        ("secrets", "") => signer::secrets(&mut b, files),
        ("quiet", "") => crate::mk4::quiet(&mut b, files),
        ("dice", mode) if matches!(b.model, Model::Mk4) => crate::mk4::dice(&mut b, files, mode),
        ("dice", mode) => signer::dice(&mut b, files, mode),
        ("receiving", "") => signer::receiving(&mut b, files),
        ("shared", "") => {
            let input = std::env::var_os("SHARED_JOURNEY_FILES").expect("the shared regtest files");
            signer::shared_wallets(&mut b, files, Path::new(&input));
        }
        ("way", from) => signer::mistakes(&mut b, files, &official, from),
        ("pulled", "") => signer::card_cuts(&mut b, files, false),
        ("dark", "") => signer::card_cuts(&mut b, files, true),
        ("many", "max") => signer::times(&mut b, files, None),
        ("many", count) => signer::many(&mut b, files, number(count)),
        ("noise", "") => signer::no_noise(&mut b, files),
        ("scanner", "") => signer::scanner(&mut b, files),
        ("scanner", "memory") => signer::scanner_memory(&mut b, files),
        ("scanner", "quiet") => signer::scanner_quiet(&mut b, files),
        ("slow", "") => signer::slow_card(&mut b, files),
        ("words", "exits") if matches!(b.model, Model::Mk4) => {
            crate::mk4::words_exit(&mut b, files)
        }
        ("words", "exits") => signer::word_exits(&mut b, files),
        ("times", "") if matches!(b.model, Model::Mk4) => crate::mk4::times(&mut b, files),
        ("times", "") => signer::times(&mut b, files, None),
        ("times", count) => signer::times(&mut b, files, Some(count.parse().expect("input count"))),
        _ => panic!("no journey {name}"),
    }
    b.picture("end");
    println!("ok {name}");
}

fn number(text: &str) -> usize {
    text.parse().expect("a number")
}

/// The official firmware installs a file from the card by its menus, where it is at this place.
fn official_installs(b: &mut Bench, name: &str, place: usize) {
    b.run(500);
    // Advanced/Tools, Upgrade Firmware, From MicroSD, the file.
    let (confirmation, scrolls) = match b.model {
        Model::Q => ("Install", 6),
        Model::Mk4 => ("WARNING", 24),
    };
    let mk4 = matches!(b.model, Model::Mk4);
    for (steps, words) in [
        (5, "Upgrade Firmware"),
        (2, "From MicroSD"),
        (1, name),
        (place, confirmation),
    ] {
        for _ in 0..steps {
            b.press("down");
        }
        let before = b.d.frame().rgba.to_vec();
        let before_text = b.text();
        let changed = |b: &Bench| {
            if mk4 {
                b.d.frame().rgba != before
            } else {
                b.text() != before_text
            }
        };
        b.press("enter");
        for _ in 0..50 {
            if b.says(words) || (mk4 && changed(b)) {
                break;
            }
            b.run(100);
        }
        // While it still draws a page, the official firmware can miss a key. Then a user presses it again.
        let missed = !changed(b);
        if missed {
            println!("Enter once more for {words:?}");
            b.press("enter");
            if mk4 {
                b.wait_for(words, 30, changed);
            }
        }
        if b.says(words) || if mk4 { words == confirmation } else { missed } {
            b.wait(words, 30);
        } else {
            // It leaves lines of its progress bar, and one through a file's name makes that unreadable here.
            // The next page tells whether this was the right one, and the end which image was installed.
            println!("a new page, without a readable {words:?}");
        }
        b.run(500);
        b.picture("official");
    }
    // To the end of its text, where it takes a yes.
    for _ in 0..scrolls {
        b.press("down");
        if matches!(b.model, Model::Mk4) {
            b.run(200);
        }
    }
    b.run(500);
    b.press("enter");
    normal_part(b);
}

/// The official firmware installs the trial image.
fn there(b: &mut Bench, files: &Files, official: &[u8]) {
    let trial = files.image("trial");
    b.card(0, &[("trial.dfu", &trial)]);
    official_installs(b, "trial.dfu", 0);
    checkpoints(b, files, official);
}

fn checkpoints(b: &mut Bench, files: &Files, official: &[u8]) {
    b.picture("trial");
    matches_flash(b, &files.image("trial"));
    b.save(&files.state("trial"));
    b.d.wallet_mut().eject_card(0).expect("no card");
    answer(b, "Update", "enter");
    b.wait("Put a card with the firmware", 60);
    b.save(&files.state("updater"));
    insert(b, official);
    choose(b, "Official firmware");
    b.save(&files.state("question"));
}

fn mk4_trial(b: &mut Bench, guide: bool, page: impl Fn(&mut Bench, &str)) {
    assert!(matches!(b.model, Model::Mk4));
    page(b, "trial");
    b.press("down");
    b.press("enter");
    b.run(500);
    let display = b.d.bitmap();
    assert_eq!((display.width, display.height), (128, 64));
    assert_ne!(display.ink[32 * 128 + 32], display.ink[32 * 128 + 96]);
    page(b, "display");
    b.press("enter");
    b.wait("Press every key", 10);
    page(b, "keys");
    b.keys("0123456789");
    b.press("enter");
    b.press("cancel");
    b.wait("### ### ### ###", 10);
    page(b, "all-keys");
    b.press("cancel");
    b.wait(TRIAL, 10);

    if !guide {
        b.card(0, &[]);
    }
    b.press("down");
    b.press("down");
    b.press("enter");
    b.wait("The card works.", 30);
    page(b, "card");
    b.press("enter");
    b.wait("Write a file?", 10);
    page(b, "write");
    b.press("enter");
    b.wait("was written.", 30);
    page(b, "written");
    assert_eq!(b.saved("oxivault-trial.txt").len(), 2200);
    b.press("enter");
    b.wait(TRIAL, 10);

    for _ in 0..3 {
        b.press("down");
    }
    b.press("enter");
    b.wait("Try both on next page", 10);
    page(b, "reset");
    b.press("enter");
    b.wait("Which reset?", 10);
    page(b, "which-reset");
    if guide {
        signer::menu(b, "By the watchdog");
        b.wait("stopped by a mistake", 120);
        page(b, "stopped");
        return;
    }
    b.press("cancel");
    b.wait(TRIAL, 10);
    for _ in 0..4 {
        b.press("down");
    }
    b.press("enter");
    b.wait("Unplug the USB cable", 10);
    b.picture("switch-off");
    b.press("enter");
    b.wait_for("a dark display", 10, |b| {
        b.d.frame()
            .rgba
            .as_chunks::<4>()
            .0
            .iter()
            .all(|pixel| pixel[0] == 0)
    });
}

/// The steps of `../../docs/first-device.md`, one after the other. Its pictures and the payment must be the
/// ones from here. With UPDATE_FRAMES they are written anew.
fn hands_on(b: &mut Bench, files: &Files, official: &[u8]) {
    if matches!(b.model, Model::Mk4) {
        return mk4_hands_on(b, files, official);
    }
    let same = |name: &str, bytes: &[u8]| {
        let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs/first-device");
        let file = file.join(name);
        if std::env::var_os("UPDATE_FRAMES").is_some() {
            std::fs::write(&file, bytes).expect("write the file");
        }
        assert!(read(&file) == bytes, "{name} is another one");
    };
    let page = |b: &mut Bench, name: &str| same(&format!("{name}.png"), &b.d.png());
    println!("step 1: the official firmware installs the trial image");
    let payment = crate::common::payment();
    let (trial, signer) = (files.image("trial"), files.image("signer"));
    b.card(
        0,
        &[
            ("trial.dfu", &trial),
            ("signer.dfu", &signer),
            ("payment.psbt", &payment),
        ],
    );
    official_installs(b, "trial.dfu", 1);
    page(b, "trial");

    println!("step 2: the tests");
    let row = |b: &mut Bench, row: usize| {
        for _ in 0..row {
            b.press("down");
        }
        b.press("enter");
    };
    row(b, 1);
    b.run(500);
    page(b, "colors");
    b.press("enter");
    b.wait("Press every key", 10);
    b.keys("qwertyuiopasdfghjklzxcvbnm0123456789");
    for key in ["up", "down", "left", "right"] {
        b.press(key);
    }
    page(b, "keys");
    b.press("cancel");
    b.press("cancel");
    b.wait(TRIAL, 10);
    row(b, 2);
    b.wait("The card works.", 30);
    b.press("enter");
    b.wait("Write a file?", 10);
    b.press("enter");
    b.wait("was written.", 30);
    page(b, "card");
    assert_eq!(b.saved("oxivault-trial.txt").len(), 2200);
    b.press("enter");
    b.wait(TRIAL, 10);
    row(b, 3);
    b.wait("Hold it to a QR code", 30);
    b.run(3000);
    b.scanner().show(b"BITCOIN");
    b.wait("7 letters", 20);
    page(b, "scanner");
    b.press("cancel");
    b.wait(TRIAL, 10);
    row(b, 4);
    b.wait("Test a reset", 10);
    b.press("enter");
    b.wait("Which reset?", 10);
    row(b, 1);
    b.wait("stopped by a mistake", 300);
    page(b, "stopped");

    let card = b.d.wallet_mut().eject_card(0).expect("card A");

    println!("step 3: back to the official firmware");
    insert(b, official);
    choose(b, "Official firmware");
    page(b, "install");
    install(b);
    official_again(b, official);

    println!("step 4: the official firmware installs the signer");
    b.d.wallet_mut().eject_card(0).expect("card B");
    b.run(1000);
    b.d.wallet_mut().insert_card(0, &card).expect("card A");
    official_installs(b, "signer.dfu", 0);
    page(b, "signer");

    println!("step 5: a signed file");
    b.unlock();
    page(b, "wallet");
    b.press("enter");
    b.wait("Which file?", 60);
    b.press("enter");
    b.wait("Output 1", 60);
    page(b, "payment");
    while !b.says("Y: sign") {
        b.press("enter");
    }
    page(b, "sign");
    b.press("y");
    b.wait("Save to the card", 60);
    b.press("enter");
    b.wait("Saved", 60);
    page(b, "saved");
    same("payment.psbt", &payment);
    same("payment-signed.psbt", &b.saved("payment-signed.psbt"));
    b.press("enter");
    b.wait("Save to the card", 60);
    b.press("down");
    b.press("down");
    b.press("enter");
    b.wait("Forget the words", 60);

    println!("step 6: back to the official firmware");
    b.card(0, &[("firmware.dfu", official)]);
    signer::menu(b, "Update");
    b.wait("File 1 of 1", 60);
    choose(b, "Official firmware");
    install(b);
    official_again(b, official);
}

fn mk4_hands_on(b: &mut Bench, files: &Files, official: &[u8]) {
    use bitcoin::{
        bip32::{DerivationPath, Xpriv},
        Address, CompressedPublicKey, Network,
    };

    let docs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../docs");
    let pictures = docs.join("first-mk4");
    let update = std::env::var_os("UPDATE_FRAMES").is_some();
    let page = |b: &mut Bench, name: &str| {
        b.settle();
        let png = b.d.png();
        let file = pictures.join(format!("{name}.png"));
        if update {
            std::fs::create_dir_all(&pictures).unwrap();
            std::fs::write(&file, &png).unwrap();
        }
        assert!(
            read(&file) == png,
            "the Mk4 guide picture {name} has changed"
        );
    };
    let payment = read(&docs.join("first-device/payment.psbt"));
    let expected = read(&docs.join("first-device/payment-signed.psbt"));
    let (trial, signer) = (files.image("trial"), files.image("signer"));
    let card_a = [
        ("trial.dfu", trial.as_slice()),
        ("signer.dfu", signer.as_slice()),
        ("payment.psbt", payment.as_slice()),
    ];
    let card_b = [("firmware.dfu", official)];

    println!("step 1: install the trial");
    b.card(0, &card_a);
    official_installs(b, "trial.dfu", 1);
    matches_flash(b, &trial);

    println!("step 2: check the display, keys, card and reset");
    mk4_trial(b, true, page);

    println!("step 3: restore the official firmware");
    let a = b.d.wallet_mut().eject_card(0).expect("card A");
    b.card(0, &card_b);
    b.press("enter");
    b.wait("File 1 of 1", 60);
    choose(b, "Official firmware");
    page(b, "install");
    install(b);
    official_again(b, official);

    println!("step 4: install the signer and rehearse using dice");
    b.d.wallet_mut().eject_card(0).expect("card B");
    b.d.wallet_mut().insert_card(0, &a).expect("card A");
    official_installs(b, "signer.dfu", 0);
    matches_flash(b, &signer);
    page(b, "signer");
    crate::mk4::dice_on(b, "12");

    println!("step 5: compare the address and sign the guide payment");
    b.unlock();
    page(b, "wallet");
    signer::menu(b, "Show the account");
    b.wait("SegWit (tb1q)", 10);
    b.press("enter");
    b.press("enter");
    b.wait("Save to the card", 60);
    b.press("enter");
    b.wait("Saved", 60);
    b.press("enter");
    signer::menu(b, "Done");
    b.wait("Wallet 1ddb040f", 10);
    let account = b.saved("watch-1ddb040f-0.txt");
    assert!(account.starts_with(b"wpkh([1ddb040f/84h/1h/0h]tpub"));
    b.keep("watch-1ddb040f-0.txt", &account);
    signer::menu(b, "Show an address");
    b.wait("SegWit (tb1q)", 10);
    b.press("enter");
    b.wait("Receiving account", 10);
    b.press("enter");
    b.wait("Address 0", 10);
    let secp = bitcoin::secp256k1::Secp256k1::new();
    let seed = bip39::Mnemonic::parse(crate::common::WORDS)
        .unwrap()
        .to_seed("TREZOR");
    let path: DerivationPath = "m/84'/1'/0'/0/0".parse().unwrap();
    let key = Xpriv::new_master(Network::Testnet, &seed)
        .unwrap()
        .derive_priv(&secp, &path)
        .unwrap();
    let expected_address = Address::p2wpkh(
        &CompressedPublicKey(key.private_key.public_key(&secp)),
        Network::Testnet,
    );
    let shown = b.ours().unwrap().rows[..4].concat().replace(' ', "");
    assert_eq!(shown, expected_address.to_string());
    b.keep("address.txt", shown.as_bytes());
    page(b, "address");
    b.press("enter");
    page(b, "address-qr");
    b.press("cancel");
    b.wait("Address 0", 10);
    b.press("cancel");
    b.wait("Wallet 1ddb040f", 10);
    b.press("enter");
    b.wait("Which file?", 60);
    b.press("enter");
    b.wait("Output 1", 60);
    page(b, "payment");
    for _ in 1..crate::common::pages(&payment).len() {
        b.press("enter");
        b.settle();
    }
    b.wait("3 sign", 10);
    page(b, "sign");
    b.press("3");
    b.wait("Save to the card", 60);
    b.press("enter");
    b.wait("Saved", 60);
    page(b, "saved");
    assert_eq!(b.saved("payment-signed.psbt"), expected);
    b.press("enter");
    signer::menu(b, "Done");
    b.wait("Wallet 1ddb040f", 10);

    println!("step 6: restore the official firmware again");
    b.card(0, &card_b);
    signer::menu(b, "Update");
    b.wait("File 1 of 1", 60);
    choose(b, "Official firmware");
    install(b);
    official_again(b, official);
}

/// The bytes of the flash from this address on.
pub fn flash(b: &Bench, from: u64, length: usize) -> Vec<u8> {
    let mut bytes = vec![0; length];
    assert!(b.d.wallet().peek(from, &mut bytes), "no memory there");
    bytes
}

fn whole_flash(b: &Bench) -> Vec<u8> {
    flash(b, FLASH.start, (FLASH.end - FLASH.start) as usize)
}

/// Waits for a page of ours with a field for keys, and presses one.
fn answer(b: &mut Bench, words: &str, key: &str) {
    b.wait(words, 60);
    b.press(key);
}

/// The first page of the trial image, or of the signer.
const TRIAL: &str = "oxivault trial";
const SIGNER: &str = "For test coins only";

fn normal_part(b: &mut Bench) {
    b.wait_for("the normal part", 300, |b| b.says(TRIAL) || b.says(SIGNER));
}

/// From the first page of one of our images into the updater, with this file on the card.
fn open(b: &mut Bench, file: &[u8]) {
    b.card(0, &[("firmware.dfu", file)]);
    enter_updater(b);
    b.wait("File 1 of 1", 60);
}

fn enter_updater(b: &mut Bench) {
    normal_part(b);
    if b.says(SIGNER) {
        b.press("enter");
        b.wait("Type the words", 10);
        signer::menu(b, "Update");
    } else {
        answer(b, "Update", "enter");
    }
}

/// The same, if the updater already waits for a card.
pub fn insert(b: &mut Bench, file: &[u8]) {
    b.card(0, &[("firmware.dfu", file)]);
    b.press("enter");
    b.wait("File 1 of 1", 60);
}

/// From the list of files to the last question.
fn choose(b: &mut Bench, says: &str) {
    watch::MEMORY.lock().clone_from(&watch::Memory::new());
    answer(b, "Enter: check", "enter");
    b.wait("Enter: go on", 60);
    b.picture("image");
    assert!(b.says(says), "{:?}", b.ours());
    memory_was_used_well();
    b.press("enter");
    type_pin(b, PIN);
    b.wait("Install this now?", 60);
    b.picture("question");
}

fn type_pin(b: &mut Bench, pin: [&str; 2]) {
    for (part, digits) in ["PIN, first part", "PIN, second part"].into_iter().zip(pin) {
        b.wait(part, 60);
        // The second key counts while the finger before it is still down. A login shows which keys counted.
        let (first, rest) = digits.split_at(1);
        b.d.hold(first).expect("a key");
        b.run(100);
        b.press(&rest[..1]);
        b.d.release(first).expect("a key");
        b.run(100);
        b.keys(&rest[1..]);
        if part == "PIN, first part" {
            b.picture("pin");
        }
        b.press("enter");
    }
}

// Long parts let the search distinguish the test PIN from numbers in firmware and card data.
const WRONG_PIN: [&str; 2] = ["739518", "628407"];

fn find_pin(b: &Bench, pin: [&str; 2], before: &[u8], when: &str, found: &mut Vec<String>) {
    let joined = pin.join("-");
    let together = format!("{}{}\0", pin[0], pin[1]);
    let mut parts = [[0; 6]; 2];
    for (to, from) in parts.iter_mut().zip(pin) {
        to[..from.len()].copy_from_slice(from.as_bytes());
    }
    let needles = [
        ("joined PIN", joined.as_bytes()),
        ("PIN digits together", together.as_bytes()),
        ("first PIN part", &parts[0][..]),
        ("second PIN part", &parts[1][..]),
    ];
    for (region, base, bytes) in signer::memories(b) {
        for (what, needle) in needles {
            if let Some(at) = bytes
                .windows(needle.len())
                .enumerate()
                .find_map(|(at, bytes)| {
                    let already_in_flash =
                        region == "the flash" && before.get(at..at + needle.len()) == Some(needle);
                    (bytes == needle && !already_in_flash).then_some(at)
                })
            {
                found.push(format!(
                    "{when}: {what} in {region} at {:#x}",
                    base + at as u64
                ));
            }
        }
    }
}

fn pin_memory(b: &mut Bench, files: &Files, case: &str) {
    let image = files.image("signer");
    insert(b, &image);
    still_works(b, &image);
    if case == "refused" {
        b.card(0, &[("a.dfu", &image), ("b.dfu", b"incomplete image")]);
        enter_updater(b);
        b.wait("File 1 of 2", 60);
    } else {
        open(b, &image);
    }
    answer(b, "Enter: check", "enter");
    answer(b, "Enter: go on", "enter");
    let flash = whole_flash(b);
    let mut found = Vec::new();
    let pin = if case == "refused" { PIN } else { WRONG_PIN };
    match case {
        "cancel" | "cancel-bad-search" => {
            b.wait("PIN, first part", 60);
            b.keys(pin[0]);
            b.press("enter");
            b.wait("PIN, second part", 60);
            b.keys(pin[1]);
            if matches!(b.model, Model::Mk4) {
                let search = if case == "cancel-bad-search" {
                    ["739519", pin[1]]
                } else {
                    pin
                };
                let mut live = Vec::new();
                find_pin(b, search, &flash, "while the PIN is typed", &mut live);
                for part in ["first PIN part", "second PIN part"] {
                    assert!(
                        live.iter().any(|hit| hit.contains(part)),
                        "the PIN search missed a typed part: {part}"
                    );
                }
                println!("the PIN search found both typed parts before cancellation");
            }
        }
        "wrong" => {
            type_pin(b, pin);
            b.wait("Wrong PIN", 60);
            find_pin(b, pin, &flash, "after a wrong PIN", &mut found);
        }
        "refused" => {
            type_pin(b, pin);
            b.wait("Install this now?", 60);
            b.press("cancel");
            answer(b, "File 1 of 2", "down");
            b.wait("File 2 of 2", 60);
            answer(b, "Enter: check", "enter");
            b.wait("Not installed", 60);
            find_pin(b, pin, &flash, "after a file was refused", &mut found);
        }
        _ => panic!("unknown PIN case {case}"),
    }
    b.press("cancel");
    if case != "refused" {
        answer(b, "File 1 of 1", "cancel");
    }
    b.wait(SIGNER, 60);
    find_pin(b, pin, &flash, "after returning to the signer", &mut found);
    assert!(found.is_empty(), "PIN remains: {found:#?}");
}

/// The emulator's memory forgives what the real one does not, but it has noted that.
fn memory_was_used_well() {
    let used = *watch::MEMORY.lock();
    println!("{used:?}");
    assert!(used.words > 100_000 && used.longest > 0);
    let wrong = (used.no_words, used.mixed, used.late);
    assert!(
        wrong == (0, 0, 0),
        "the outer memory is not used by its rules: {wrong:?}"
    );
}

/// Yes to the last question. The watchdog must not run from here until the device starts again.
fn install(b: &mut Bench) {
    let no_watchdog = || {
        assert!(
            !watch::WATCHDOG.load(Ordering::Relaxed),
            "the watchdog runs"
        )
    };
    no_watchdog();
    b.press("enter");
    let resets = watch::RESETS.load(Ordering::Relaxed);
    let mut looks = 0;
    while watch::RESETS.load(Ordering::Relaxed) == resets {
        no_watchdog();
        b.run(20);
        looks += 1;
        assert!(
            looks % 50 != 0 || !b.says("Not installed"),
            "the boot program refuses: {:?}",
            b.ours()
        );
        if looks == 40 {
            b.picture("installing");
        }
        assert!(looks < 6000, "the installation does not end");
    }
    println!("watchdog off at {looks} looks during the installation");
}

/// The updater shows the official file. It installs that, and the official firmware is as it was.
pub fn back_by_card(b: &mut Bench, official: &[u8]) {
    choose(b, "Official firmware");
    install(b);
    official_starts(b, official);
}

/// The official firmware starts, and is in the flash as it was published.
fn official_starts(b: &mut Bench, official: &[u8]) {
    b.wait(stock_pin_title(b.model), 120);
    b.picture("official");
    matches_flash(b, official);
}

/// It also takes the PIN from before.
fn official_again(b: &mut Bench, official: &[u8]) {
    official_starts(b, official);
    b.stock_pin();
    b.wait(
        match b.model {
            Model::Q => "Advanced",
            Model::Mk4 => "Import Existing",
        },
        60,
    );
    b.picture("official");
}

fn stock_pin_title(model: Model) -> &'static str {
    match model {
        Model::Q => "Enter first part",
        Model::Mk4 => "Enter PIN Prefix",
    }
}

/// The updater shows another one of our images, and installs it. That is there when its menu is.
pub fn install_ours(b: &mut Bench, file: &[u8]) {
    choose(b, "Developer firmware");
    install(b);
    normal_part(b);
    b.picture("next");
    matches_flash(b, file);
}

/// Our normal part fails. The updater comes up by itself, and has the official firmware installed.
fn broken(b: &mut Bench, file: &[u8], official: &[u8]) {
    insert(b, file);
    choose(b, "Developer firmware");
    b.card(0, &[("firmware.dfu", official)]);
    install(b);
    let resets = watch::RESETS.load(Ordering::Relaxed);
    b.wait_for("the updater", 300, |b| {
        assert!(
            watch::RESETS.load(Ordering::Relaxed) < resets + 3,
            "it starts over and over"
        );
        b.says("stopped by a mistake")
    });
    b.picture("stopped");
    matches_flash(b, file);
    b.press("enter");
    back_by_card(b, official);
}

/// The updater has no watchdog. So a fault with a stack that is used up, while the registers for fractions
/// wait for their place on it, must still end in a new start.
fn deep(b: &mut Bench) {
    const STACK_POINTER: u8 = 13;
    let resets = watch::RESETS.load(Ordering::Relaxed);
    let core = b.d.wallet().core().expect("a processor");
    core.set_reg(STACK_POINTER, 0x2000_0010);
    b.goto(&[]);
    normal_part(b);
    assert_eq!(watch::RESETS.load(Ordering::Relaxed), resets + 1);
    assert!(!b.says("stopped by a mistake"));
}

/// The harness itself on trial: an image with a fault in what the proofs do not see, from
/// `../../scripts/spoiled.py`, must not come through.
fn spoiled(b: &mut Bench, files: &Files, official: &[u8], what: &str) {
    let image = files.image(&format!("spoiled-{what}"));
    let says = match what {
        "watchdog" => "the watchdog runs",
        "pause" | "bytes" => "the outer memory is not used by its rules",
        "address" => "the boot program refuses",
        "mark" => "it starts over and over",
        _ => panic!("no fault {what}"),
    };
    seen(what, says, || {
        if what == "mark" {
            return broken(b, &image, official);
        }
        insert(b, &image);
        choose(b, "Developer firmware");
        b.card(0, &[("firmware.dfu", official)]);
        install(b);
        // The other way into the updater, and a start less than by the menu.
        b.held("cancel", "Here you install another", 60);
        b.press("enter");
        b.wait("File 1 of 1", 60);
        back_by_card(b, official);
    });
}

/// Passes if this fails with these words.
pub fn seen(what: &str, says: &str, way: impl FnOnce()) {
    let way = catch_unwind(AssertUnwindSafe(way));
    let failure = way.expect_err("nobody has seen the fault");
    let text = failure.downcast_ref::<String>().map(String::as_str);
    let text = text
        .or(failure.downcast_ref::<&str>().copied())
        .expect("a text");
    assert!(text.contains(says), "another failure: {text}");
    println!("seen: {what}: {text}");
}

/// The computer's end of the cable.
struct Cable<'a>(&'a mut Bench);

impl send::Plug for Cable<'_> {
    fn send(&mut self, report: &[u8; send::REPORT]) -> Result<(), String> {
        if report[0] == b'I' {
            // Now the image is installed, and the boot program reads the memory in its own way.
            memory_was_used_well();
            assert!(
                !watch::WATCHDOG.load(Ordering::Relaxed),
                "the watchdog runs"
            );
        }
        self.0.d.wallet_mut().usb_send(report);
        // The computer sends one report in a millisecond, and so many wait at most.
        if report[0] != b'D' || report[2] == 0 {
            self.0.run(1);
        }
        Ok(())
    }
    fn receive(&mut self) -> Result<[u8; send::REPORT], String> {
        for _ in 0..60_000 {
            let bytes = self.0.d.wallet_mut().usb_take();
            if !bytes.is_empty() {
                return Ok(bytes[..].try_into().expect("one report"));
            }
            self.0.run(1);
            if !self.0.d.wallet().usb_ready() {
                return Err("the device is gone".into());
            }
        }
        Err("no answer".into())
    }
    fn again(&mut self) -> Result<(), String> {
        for there in [false, true] {
            self.0
                .wait_for("the plug", 60, |b| b.d.wallet().usb_ready() == there);
        }
        // Before this the boot program has tried the memory in its own way.
        watch::MEMORY.lock().clone_from(&watch::Memory::new());
        Ok(())
    }
}

struct Owner(Vec<String>);

impl send::User for Owner {
    fn agrees(&mut self, question: &str) -> bool {
        println!("the computer asks: {question}");
        self.0.push(question.into());
        true
    }
    fn pin(&mut self) -> Option<[Vec<u8>; 2]> {
        Some(PIN.map(Into::into))
    }
}

/// The way back without a look at the display, a key or a card.
fn usb(b: &mut Bench, official: &[u8]) {
    b.d.wallet_mut().eject_card(0).expect("no card");
    if matches!(b.model, Model::Q) {
        b.d.wallet_mut().external_power(true).expect("the cable");
    }
    b.wait_for("the plug", 60, |b| b.d.wallet().usb_ready());
    let mut owner = Owner(Vec::new());
    send::send(&mut Cable(b), &mut owner, official).expect("the way over USB");
    assert!(owner.0[0].contains("the official firmware"));
    assert!(!watch::WATCHDOG.load(Ordering::Relaxed));
    official_again(b, official);
}

fn usb_queue(b: &mut Bench) {
    b.d.wallet_mut().external_power(true).expect("the cable");
    b.wait_for("the plug", 60, |b| b.d.wallet().usb_ready());
    let mut report = [0; send::REPORT];
    // An unknown command gets an immediate reply and leaves the updater where it is.
    report[0] = b'Z';
    for _ in 0..3 {
        b.d.wallet_mut().usb_send(&report);
        b.run(10);
    }
    let mut answers = Vec::new();
    for _ in 0..2000 {
        answers.extend_from_slice(&b.d.wallet_mut().usb_take());
        if answers.len() >= 3 * send::REPORT {
            break;
        }
        b.run(1);
    }
    assert_eq!(answers.len(), 3 * send::REPORT, "a queued report was lost");
    for answer in answers.as_chunks::<{ send::REPORT }>().0 {
        assert_eq!(&answer[..2], &[b'Z', 1]);
    }
}

fn usb_pin_memory(b: &mut Bench, file: &[u8]) {
    struct StopAfterPin(Option<[&'static str; 2]>);
    impl send::User for StopAfterPin {
        fn agrees(&mut self, question: &str) -> bool {
            !question.starts_with("Install it now?")
        }
        fn pin(&mut self) -> Option<[Vec<u8>; 2]> {
            self.0.take().map(|parts| parts.map(Into::into))
        }
    }

    b.d.wallet_mut().eject_card(0).expect("no card");
    if matches!(b.model, Model::Q) {
        b.d.wallet_mut().external_power(true).expect("the cable");
    }
    b.wait_for("the plug", 60, |b| b.d.wallet().usb_ready());
    let flash = whole_flash(b);
    let mut found = Vec::new();
    for (pin, when) in [
        (WRONG_PIN, "after the trial refused a USB PIN"),
        (PIN, "after the trial accepted a USB PIN"),
    ] {
        let result = send::send(&mut Cable(b), &mut StopAfterPin(Some(pin)), file);
        assert_eq!(result, Err("stopped".into()));
        find_pin(b, pin, &flash, when, &mut found);
    }
    assert!(found.is_empty(), "PIN remains: {found:#?}");
}

/// When the power fails: milliseconds after a key, or once so many KB of the flash are new.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Cut {
    Reading(u64),
    Question(u64),
    Installing(u64),
    Written(u64),
}
use Cut::*;

/// The boot program takes a second to verify the image, and then writes it. Our image has 256 KB. The
/// flash behind it still has the official firmware, which is written once more, so it has holes meanwhile.
const CUTS: [Cut; 15] = [
    Reading(300),
    Reading(1500),
    Reading(3000),
    Reading(5500),
    Question(100),
    Installing(50),
    Installing(600),
    Installing(1100),
    Written(1),
    Written(40),
    Written(100),
    Written(160),
    Written(220),
    Written(252),
    Installing(1700),
];
pub const CUT_POINTS: usize = CUTS.len();

/// The power fails, and comes back. Either the device starts, or the boot program wants a card. That must
/// have the file that was being installed, and no other.
fn cut(b: &mut Bench, files: &Files, official: &[u8], point: usize) {
    let trial = inside(&files.image("trial"), b.model);
    if matches!(CUTS[point], Reading(_)) {
        insert(b, official);
    }
    if !matches!(CUTS[point], Question(_)) {
        b.press("enter");
    }
    match CUTS[point] {
        Reading(ms) | Question(ms) | Installing(ms) => b.run(ms),
        Written(kb) => {
            let (old, new) = (&trial, inside(official, b.model));
            // The first word from there on that tells them apart.
            let at = (1024 * (kb as usize - 1)..)
                .step_by(4)
                .find(|&i| old[i..i + 4] != new[i..i + 4]);
            let at = at.expect("two images");
            for _ in 0..3000 {
                if flash(b, IMAGE + at as u64, 4) == new[at..at + 4] {
                    break;
                }
                b.run(2);
            }
            assert_eq!(
                flash(b, IMAGE + at as u64, 4),
                new[at..at + 4],
                "the write never reached {kb} KB"
            );
        }
    }
    b.picture("cut");
    let now = flash(b, IMAGE, trial.len());
    let written = now
        .chunks(1024)
        .zip(trial.chunks(1024))
        .filter(|(now, old)| now != old)
        .count();
    let new = inside(official, b.model);
    let missing = flash(b, IMAGE, new.len())
        .chunks(1024)
        .zip(new.chunks(1024))
        .filter(|(now, new)| now != new)
        .count();
    // Without the card, to see whether the device needs it.
    b.d.wallet_mut().eject_card(0).expect("the card");
    b.d.wallet_mut().power_cycle().expect("off and on");
    println!(
        "cut at {:?}, {written} KB of the flash are new, {missing} KB are missing",
        CUTS[point]
    );
    let limit = match b.model {
        Model::Q => 400,
        Model::Mk4 => 90,
    };
    b.wait_for("a start", limit, |b| {
        b.says(TRIAL) || b.says(stock_pin_title(b.model)) || b.says("Insert Card")
    });
    b.picture("start");
    if b.says(TRIAL) {
        assert!(
            flash(b, IMAGE, trial.len()) == trial,
            "the flash has changed"
        );
        println!("our image starts");
        return;
    }
    if b.says("Insert Card") {
        assert!(written > 0 && missing > 0, "it has a whole image");
        if CUTS[point] == Written(100) {
            // Another good file does not help. With the right one 20 seconds are more than enough.
            b.card(0, &[("firmware.dfu", &files.replacement())]);
            b.run(20_000);
            b.picture("another");
            assert!(flash(b, IMAGE, trial.len()) == now, "it took another file");
            b.d.wallet_mut().eject_card(0).expect("the card");
            b.run(1000);
            println!("another file is refused");
        }
        b.card(0, &[("firmware.dfu", official)]);
        println!("the boot program wants the card, and installs from it");
    }
    official_starts(b, official);
}

/// How many of the wrong files and changed bits each of the parallel journeys has.
const PART: usize = 11;

fn wrong_board(b: &mut Bench, files: &Files) {
    let (other, refusal) = match b.model {
        Model::Q => ("images-mk4", "not for the Coldcard Q"),
        Model::Mk4 => ("images", "not for the Mk4"),
    };
    let image = read(&files.images.with_file_name(other).join("trial.dfu"));
    let before = whole_flash(b);
    insert(b, &image);
    answer(b, "Enter: check", "enter");
    b.wait(refusal, 60);
    b.picture("other-board");
    assert!(whole_flash(b) == before, "the flash has changed");
    let good = files.replacement();
    insert(b, &good);
    still_works(b, &good);
}

/// Files that are refused, each with its reason, and none of them changes the flash.
fn wrong_files(b: &mut Bench, files: &Files, part: usize) {
    let good = files.replacement();
    let mut all = wrong::files_for(&inside(&good, b.model), b.model);
    all.extend((0..50).map(|i| wrong::Wrong {
        name: "one bit",
        file: wrong::bit(&good, i),
        says: "Not installed",
    }));
    let official = official_image(files.model, &files.official);
    all.push(wrong::Wrong {
        name: "official without its end",
        file: official[..official.len() - 1].to_vec(),
        says: "This is not a firmware file.",
    });
    let before = whole_flash(b);
    let mine: Vec<_> = all.iter().skip(PART * part).take(PART).collect();
    assert!(!mine.is_empty());
    for w in &mine {
        insert(b, &w.file);
        answer(b, "Enter: check", "enter");
        b.wait("Not installed", 60);
        assert!(b.says(w.says), "{}: {:?}", w.name, b.ours());
        if w.name != "one bit" {
            b.picture(w.name);
        }
        println!(
            "refused: {}: {:?}",
            w.name,
            b.ours().expect("a page").rows.join(" ")
        );
    }
    assert!(whole_flash(b) == before, "the flash has changed");
    insert(b, &good);
    still_works(b, &good);
}

/// After refusals, a good file is still installed.
fn still_works(b: &mut Bench, good: &[u8]) {
    choose(b, "Developer firmware");
    install(b);
    normal_part(b);
    matches_flash(b, good);
}

/// No card, an empty one, one without a file system, one that is pulled out, and a wrong PIN.
fn refused(b: &mut Bench, files: &Files) {
    let good = files.replacement();
    let before = whole_flash(b);
    b.d.wallet_mut().eject_card(0).expect("no card");
    let page = |b: &mut Bench, words: &str| {
        b.wait(words, 60);
        b.picture("refused");
        println!("refused: {:?}", b.ours().expect("a page").rows.join(" "));
    };
    answer(b, "Update", "enter");
    page(b, "Put a card with the firmware");
    b.blank_card(0);
    b.press("enter");
    page(b, "There is no firmware on this card");
    b.d.wallet_mut()
        .insert_card(0, &vec![0; 32 << 20])
        .expect("a card without a format");
    b.press("enter");
    page(b, "not in FAT format");
    b.card(0, &[("firmware.dfu", &good)]);
    b.press("enter");
    answer(b, "Enter: check", "enter");
    b.wait("Reading", 10);
    b.run(300);
    b.d.wallet_mut().eject_card(0).expect("the card out");
    page(b, "The card");
    b.card(0, &[("firmware.dfu", &good)]);
    b.press("enter");
    answer(b, "Enter: check", "enter");
    answer(b, "Enter: go on", "enter");
    type_pin(b, ["73", "1948"]);
    page(b, "Wrong PIN");
    assert!(b.says("12 attempts left"), "{:?}", b.ours());
    assert!(whole_flash(b) == before, "the flash has changed");
    b.press("cancel");
    still_works(b, &good);
}

/// A unit without a PIN, which no menu of the official firmware can bring about: straight from the
/// soldering line, with our image in the place of the official one. The user sets a PIN in the updater.
fn fresh(files: &Files, out: &Path) {
    let unit = out.join("unit.dfu");
    std::fs::create_dir_all(out).expect("folder for pictures");
    self::unit(&files.factory, &files.images.join("signer.dfu"), &unit);
    let mut b = Bench::new(&unit, out);
    let trial = files.image("trial");
    open(&mut b, &trial);
    answer(&mut b, "Enter: check", "enter");
    answer(&mut b, "Enter: go on", "enter");
    b.wait("No PIN yet", 60);
    b.picture("refused");
    b.press("enter");
    for title in ["New PIN", "Again"] {
        for (part, digits) in ["first part", "second part"].into_iter().zip(PIN) {
            b.wait(&format!("{title}, {part}"), 60);
            b.keys(digits);
            b.press("enter");
        }
    }
    type_pin(&mut b, PIN);
    b.wait("Install this now?", 60);
    install(&mut b);
    b.wait(TRIAL, 300);
    b.picture("end");
    matches_flash(&b, &trial);
}

/// Writes what the soldering line would put on a device, with this image in the place of the official one.
pub fn unit(factory: &Path, image: &Path, out: &Path) {
    let file = with_image(&read(factory), &inside(&read(image), Model::Q));
    std::fs::write(out, file).expect("write the unit");
}

/// The file for the soldering line has two parts: the firmware and the boot program. This gives it another
/// firmware.
fn with_image(factory: &[u8], image: &[u8]) -> Vec<u8> {
    const HEAD: usize = 11 + 274;
    let number = |at: usize| u32::from_le_bytes(factory[at..at + 4].try_into().unwrap()) as usize;
    assert_eq!((number(HEAD) as u64, number(HEAD - 4)), (IMAGE, 2));
    let boot = &factory[HEAD + 8 + number(HEAD + 4)..factory.len() - 16];
    let part = [
        &(IMAGE as u32).to_le_bytes()[..],
        &(image.len() as u32).to_le_bytes(),
        image,
        boot,
    ]
    .concat();
    let mut file = [&factory[..HEAD], &part, &factory[factory.len() - 16..]].concat();
    let all = file.len() as u32 - 16;
    file[6..10].copy_from_slice(&all.to_le_bytes());
    file[HEAD - 8..HEAD - 4].copy_from_slice(&(part.len() as u32).to_le_bytes());
    sum_again(&mut file);
    file
}
