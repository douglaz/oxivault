//! The journeys S1 to S9 of the specification: the signer as the normal part, on the unit that the
//! official firmware has set up.

use crate::bench::{Bench, MS};
use crate::common::scenes::{self, scene, Scene};
use crate::common::{at, payment, psbt, psbt_filled, shop, Card, To, WORDS};
use crate::roads::{self, Files};
use crate::twin;
use oxivault_signer_core::{MAX_INPUTS, MAX_OUTPUTS};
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
    for _ in 0..4 {
        b.press("down");
    }
    b.press("enter");
    b.wait("File 1 of 1", 60);
    nothing_secret(b, "the updater, asked for from the wallet");
    roads::back_by_card(b, official);
}

/// S4: one scene after the other, each from the same start.
pub fn scenes(b: &mut Bench, files: &Files, names: &str) {
    for name in names.split('+') {
        let scene = scene(name);
        b.load(&files.state(if scene.locked { "signer" } else { "wallet" }));
        twin::play(b, name, &scene);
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
            script: format!("{start}enter {next}\ntype y\n"),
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
            script += &format!("enter {next}\ntype y\n");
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

/// Everything secret that belongs to the test words, and to the keys of [`payment`], in all the ways that
/// the chip may keep it: as it is, back to front, and in words of 4 or 8 bytes.
struct Secrets(HashMap<[u8; 8], &'static str>);

impl Secrets {
    fn new() -> Self {
        let mut all = Secrets(HashMap::new());
        let typed: String = WORDS.split(' ').map(|w| &w[..4]).collect();
        all.add("the words", WORDS.as_bytes(), false);
        all.add("the letters of the words", typed.as_bytes(), false);
        let keys = crate::keys::all();
        for (what, bytes) in keys {
            all.add(what, &bytes, true);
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
fn memories(b: &Bench) -> Vec<(&'static str, u64, Vec<u8>)> {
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

fn secrets_in(b: &Bench) -> Vec<String> {
    let secrets = Secrets::new();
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

fn nothing_secret(b: &Bench, when: &str) {
    let found = secrets_in(b);
    assert!(found.is_empty(), "{when}: {found:#?}");
    println!("nothing secret: {when}");
}

fn something_secret(b: &Bench, when: &str) {
    let found = secrets_in(b);
    println!("{when}: {found:#?}");
    // The search itself on trial. While the wallet is open its keys must be there, and only inside.
    assert!(found.iter().any(|f| f.contains("private key")), "{when}");
    assert!(
        found.iter().all(|f| f.contains("the inner memory")),
        "{when}: outside of the chip"
    );
    assert!(
        !found.iter().any(|f| f.contains("the words")
            || f.contains("passphrase")
            || f.contains("seed")
            || f.contains("tweak")),
        "{when}: more than the wallet needs"
    );
}

/// S6: what is left of the secrets, and where.
pub fn secrets(b: &mut Bench, files: &Files) {
    let wallet = files.state("wallet");
    for file in [payment(), crate::common::tap_payment(1)] {
        b.load(&wallet);
        something_secret(b, "with a wallet");
        b.card(0, &[("a.psbt", &file)]);
        signed(b);
        something_secret(b, "after signing");
        b.press("enter");
        b.wait("Saved", 60);
        b.press("enter");
        b.wait("Save to the card", 60);
        b.press("down");
        b.press("down");
        b.press("enter");
        b.wait("Forget the words", 60);
        something_secret(b, "after saving");
        for _ in 0..3 {
            b.press("down");
        }
        b.press("enter");
        b.wait("For test coins only", 60);
        nothing_secret(b, "after Forget the words");
    }

    b.load(&wallet);
    // The state may have a card in it, with a firmware file or without.
    b.blank_card(0);
    menu(b, 4);
    b.wait("There is no firmware on this card", 60);
    nothing_secret(b, "the updater's first page");

    for cable in [true, false] {
        b.load(&wallet);
        switched_off(b, cable, |b| menu(b, 5));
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
        ("trial", "the menu of the trial image", |b| menu(b, 5)),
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
fn menu(b: &mut Bench, row: usize) {
    for _ in 0..row {
        b.press("down");
    }
    b.press("enter");
}

/// So large that writing it takes many blocks.
fn twelve_coins() -> Vec<u8> {
    let coins: Vec<_> = (0..12).map(|i| (at(false, i), 40_000_000)).collect();
    psbt(&coins, &[(479_990_000, shop())])
}

/// From the wallet to the menu behind the signature, with one file on the card.
fn signed(b: &mut Bench) {
    b.press("enter");
    b.wait("Which file?", 60);
    b.press("enter");
    b.wait("Output 1", 60);
    while !b.says("Y: sign") {
        b.press("enter");
    }
    b.press("y");
    b.wait("Save to the card", 60);
}

/// The device goes dark, has nothing secret, and stays off with the watchdog running. The way into this
/// is up to the caller.
fn switched_off(b: &mut Bench, cable: bool, how: impl Fn(&mut Bench)) {
    b.d.wallet_mut().external_power(cable).expect("the power");
    let resets = watch::RESETS.load(Ordering::Relaxed);
    how(b);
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
            b.keys("lega");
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
                b.d.hold("enter").expect("a key");
                while written(b) == before {
                    b.run(1);
                }
                println!("{} bytes are written", written(b) - before);
                assert!(
                    b.says("Writing to the card") && !b.names().contains(&"a-signed.psbt".into())
                );
            }
        }
        "scanning" => {
            menu(b, 1);
            b.wait("Scan the QR codes", 60);
        }
        _ => panic!("no place {place}"),
    }
    b.picture(place);
    let resets = watch::RESETS.load(Ordering::Relaxed);
    match end {
        "cancel" => {
            b.d.wallet_mut().power_cycle().expect("off and on");
            b.held("cancel", "Here you install another", 60);
        }
        "crash" | "hang" => {
            b.goto(if end == "crash" { NOWHERE } else { FOREVER });
            b.wait_for("the updater", 60, |b| b.says("stopped by a mistake"));
            assert_eq!(watch::RESETS.load(Ordering::Relaxed), resets + 1);
        }
        _ => panic!("no end {end}"),
    }
    if place == "writing" {
        b.d.release("enter").expect("a key");
        b.run(100);
        assert!(
            b.says("stopped by a mistake"),
            "Enter was taken for a press"
        );
    }
    nothing_secret(b, "the updater after that");
    b.picture("updater");
    b.card(0, &[("firmware.dfu", official)]);
    b.press("enter");
    b.wait("File 1 of 1", 60);
    roads::back_by_card(b, official);
}

/// There is no program at the first place. At the second one the program waits for a reset, without an end.
const NOWHERE: &[u8] = &[];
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
                0 => "cancel\nenter\n",
                1 => "left\ntype y\nright\ntype y\nenter\nenter\ndown 2\nenter\n",
                _ => "type y\nenter\nenter\ndown 2\nenter\n",
            };
            scene.files.push((format!("{i:02}.psbt"), file));
            // The signed files are in the list too, behind the one that they belong to.
            scene.script += &format!("enter\ndown @{i}\nenter\nenter {next}\n{end}");
        }
        let names: Vec<_> = scene.files.iter().map(|(name, _)| name.clone()).collect();
        scene.script = places(&scene.script, &names);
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
fn places(script: &str, names: &[String]) -> String {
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
            if line == "type y" && !list.contains(&names[current].replace(".psbt", "-signed.psbt"))
            {
                list.push(names[current].replace(".psbt", "-signed.psbt"));
            }
        }
    }
    out
}

/// How deep the stack was ever used: below that it is as empty as the start has left it. The part near
/// the top is wiped after each use of a secret, so this is the depth below that.
fn stack_used(b: &Bench) -> usize {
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
    switched_off(b, false, |b| menu(b, 5));
    b.load(&files.state("wallet-no-noise"));
    stays_on(b, |b| menu(b, 5));
}

/// How long somebody waits, from the key to the page, in milliseconds and in cycles of the core. The
/// emulated core reads the flash without waiting, as the real one does as long as its cache helps.
pub fn times(b: &mut Bench, files: &Files, tap: Option<usize>) {
    let measure = |b: &mut Bench, what: &str, key: &str, page: &str| {
        let cycles = |b: &Bench| b.d.wallet().core().expect("a core").cycles();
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
    if let Some(n) = tap {
        assert!([1, 20, MAX_INPUTS].contains(&n));
        cases.push((format!("{n} Taproot inputs"), crate::common::tap_payment(n)));
    } else {
        b.load(&files.state("signer"));
        b.unlock_but_for_enter();
        measure(b, "making the keys", "enter", "Wallet 1ddb040f");
        // One has as many fields to compare as a file can have, and the last one is as large as a file for
        // this device can be.
        for (inputs, outputs, others, more) in [
            (2, 2, 0, 0),
            (20, 2, 0, 0),
            (MAX_INPUTS, 2, 0, 0),
            (MAX_INPUTS, MAX_OUTPUTS, 0, 0),
            (MAX_INPUTS, MAX_OUTPUTS, 0, 95),
            (5, 2, 1000, 0),
        ] {
            let coins: Vec<_> = (0..inputs as u32)
                .map(|i| (at(i % 2 == 1, i), 10_000_000))
                .collect();
            let paid = 9_000_000 / outputs as u64;
            let mut to: Vec<_> = (1..outputs as u32).map(|_| (paid, shop())).collect();
            to.push((paid, To::Own(at(true, 9))));
            let file = psbt_filled(others, more, &coins, &to);
            cases.push((
                format!("{inputs} inputs, {outputs} outputs, {more} fields more"),
                file,
            ));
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
        while !b.says("Y: sign") {
            b.press("enter");
        }
        measure(b, &format!("signing {what}"), "y", "Save to the card");
        println!("stack after signing {what}: {} bytes", stack_used(b));
        measure(b, &format!("saving {what}"), "enter", "Saved");
        // Counted from the start of this case.
        let hungry = watch::HUNGRY.load(Ordering::Relaxed) / 32;
        println!("time without food for the watchdog: {hungry} ms at most, of 4000");
    }
}

/// S3: a scanner that somebody has set to another speed, one that needs its time, texts that break off or
/// are too long, and one that comes slowly.
pub fn scanner(b: &mut Bench, files: &Files) {
    let part = scenes::codes(&payment()).remove(0);
    let open = |b: &mut Bench| {
        b.load(&files.state("wallet"));
        menu(b, 1);
    };
    let reads = |b: &mut Bench| {
        b.wait("Hold the scanner to", 30);
        b.scanner().show(&part);
        b.wait("Parts read:", 10);
    };
    for speed in [57_600, 115_200, 38_400, 19_200] {
        b.load(&files.state("wallet"));
        b.scanner().boot_at(speed);
        menu(b, 1);
        reads(b);
        println!("a scanner at {speed} is found");
    }
    b.scanner().boot_at(9600);

    b.load(&files.state("wallet"));
    b.scanner().mute(true);
    menu(b, 1);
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
            "speed" => scanner(&mut b, &mine),
            "dark" | "power" | "stack" => secrets(&mut b, &mine),
            "unread" => card_cuts(&mut b, &mine, false),
            "order" => card_cuts(&mut b, &mine, true),
            _ => {}
        }
    });
}
