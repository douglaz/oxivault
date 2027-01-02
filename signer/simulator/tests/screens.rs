//! Scripts of key presses. Every frame is compared with a stored picture, and read back.

mod common;
use common::scenes::{codes, long_passphrase, scene, three_coins, Scene};
use common::*;
use oxivault_signer_core::{receiving_address, Master};
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_screen::End;
use oxivault_signer_simulator::{Seen, Simulator, QR_CODE};

/// Plays a scene, which leaves its card.
fn play(scene: &Scene) -> (Card, Simulator, Vec<Seen>) {
    let card = Card::of(scene);
    let unlock = if scene.locked { "" } else { UNLOCK };
    let (done, seen) = card.run(&format!("{unlock}{}", scene.script));
    (card, done, seen)
}

fn titles(seen: &[Seen]) -> Vec<&str> {
    let mut titles: Vec<&str> = seen.iter().map(|s| s.title.as_str()).collect();
    titles.dedup();
    titles
}

#[test]
fn from_the_words_to_the_signed_file() {
    let (card, done, seen) = play(&scene("journey"));
    same_picture("journey", &done.frames);
    let end = seen
        .iter()
        .position(|s| s.title.starts_with("Wallet"))
        .unwrap();
    assert_eq!(seen[end].title, "Wallet 1ddb040f");
    assert_eq!(
        titles(&seen[end + 1..]),
        [
            "One moment",
            "Which file?",
            "One moment",
            "Output 1 of 2: payment",
            "Output 2 of 2: change",
            "Output 1 of 2: payment",
            "Output 2 of 2: change",
            "Totals",
            "Sign this transaction?",
            "One moment",
            "Signed",
            "One moment",
            "Saved",
            "Signed",
            "Wallet 1ddb040f",
        ]
    );
    let signed = card.read("lunch-signed.psbt");
    assert!(signed.starts_with(b"psbt\xff"));
    // Two signatures, each with the public key as its name.
    assert_eq!(signed.len() / 100, payment().len() / 100 + 2);
    // Nothing of the words is on a frame after they were typed.
    for word in WORDS.split(' ') {
        assert!(seen[end..].iter().all(|s| !s.rows.concat().contains(word)));
    }
}

#[test]
fn typing_words() {
    let (_, done, seen) = play(&scene("words"));
    same_picture("words", &done.frames);
    assert!(seen.iter().any(|s| s.rows[4] == "cactus"));
    let last_words = seen.iter().filter(|s| s.rows[0] == "The last word was");
    let last_words: Vec<&str> = last_words.map(|s| s.rows[1].as_str()).collect();
    assert_eq!(last_words, ["cable", "salmon", "cable", "act"]);
    // Leaving goes back to the start.
    assert_eq!(seen.last().unwrap().title, "Oxivault signer");
}

#[test]
fn wrong_words_can_be_corrected() {
    let (_, done, seen) = play(&scene("wrong-words"));
    let refused = seen.iter().position(|s| s.title == "Refused").unwrap();
    same_picture("wrong-words", &done.frames[refused - 1..]);
    assert_eq!(
        seen[refused].rows.join(" ").trim(),
        "The words are wrong: their checksum does not fit."
    );
    assert!(seen[refused].warns);
    assert_eq!(seen.last().unwrap().title, "Wallet 1ddb040f");
}

#[test]
fn a_long_passphrase_can_be_seen_in_full() {
    let passphrase = long_passphrase();
    let (_, done, seen) = play(&scene("passphrase"));
    // Switching off clears the page.
    assert_eq!(seen.last().unwrap().title, "");
    let shown = seen.len() - 2;
    same_picture("passphrase", &done.frames[shown..=shown]);
    let last = &seen[shown];
    assert_eq!(last.title, "Passphrase full");
    assert!(last.keys.starts_with("126 chars "));
    // A space at the end of a row cannot be seen.
    let rows = passphrase.as_bytes()[..126].chunks(21);
    let rows: Vec<String> = rows
        .map(|r| String::from_utf8(r.to_vec()).unwrap())
        .collect();
    let rows: Vec<&str> = rows.iter().map(|r| r.trim_end()).collect();
    assert_eq!(last.rows.each_ref().map(|r| r.as_str()).to_vec(), rows);
}

/// The frames of a review, from its first page to its last.
fn review(file: &[u8]) -> (Vec<Vec<u8>>, Vec<Seen>) {
    let count = pages(file).len();
    let (_, done, seen) = play(&scenes::review(file));
    let start = seen.len() - count;
    // What is on the frames is what the core says, letter by letter.
    for (i, (page, seen)) in pages(file).iter().zip(&seen[start..]).enumerate() {
        assert_eq!((&seen.title, &seen.rows), (&page.0, &page.1));
        let place = format!("{}/{count}", i + 1);
        assert_eq!(seen.keys.split(' ').next(), Some(&place[..]));
        assert_eq!(seen.warns, page.0.starts_with("Warning"));
        assert_eq!(seen.keys.ends_with("Y: sign"), i + 1 == count);
    }
    (done.frames[start..].to_vec(), seen[start..].to_vec())
}

#[test]
fn lock_pages() {
    let mut file = bitcoin::Psbt::deserialize(&payment()).unwrap();
    file.unsigned_tx.lock_time = bitcoin::absolute::LockTime::from_consensus(499_999_999);
    file.unsigned_tx.input[0].sequence = bitcoin::Sequence::MAX;
    file.unsigned_tx.input[1].sequence = bitcoin::Sequence(65_535);
    let (frames, seen) = review(&file.serialize());
    let height = seen.len() - 3;
    assert_eq!(seen[height].title, "Block height");
    assert_eq!(seen[height].rows[3], "499999999");
    assert_eq!(seen[height + 1].title, "Age of the coins");
    assert_eq!(seen[height + 1].rows[2], "65535");
    let mut pictures = frames[height..height + 2].to_vec();
    for sequence in [0x0040_0001, 0xfffffffe] {
        file.unsigned_tx.input[1].sequence = bitcoin::Sequence(sequence);
        file.unsigned_tx.lock_time = bitcoin::absolute::LockTime::from_consensus(500_000_000);
        let card = Card::new(&[("a.psbt", &file.serialize())]);
        let (done, seen) = card.run(&format!("{UNLOCK}enter\nenter\n"));
        assert_eq!(seen.last().unwrap().title, "Refused");
        pictures.push(done.frames.last().unwrap().clone());
    }
    same_picture("locks", &pictures);
}

#[test]
fn every_kind_of_output_and_warning() {
    let file = |name| scene(name).files.remove(0).1;
    let (frames, seen) = review(&file("outputs"));
    same_picture("outputs", &frames);
    let warnings = seen.iter().filter(|s| s.warns).map(|s| s.title.as_str());
    let warnings: Vec<&str> = warnings.collect();
    assert_eq!(warnings, ["Warning: high fee", "Warning: not change"]);

    let (frames, seen) = review(&file("no-payment"));
    same_picture("no-payment", &frames);
    assert!(seen.iter().any(|s| s.title == "Warning: no payment"));
}

#[test]
fn the_largest_files_and_amounts() {
    // 64 outputs with the longest addresses.
    let coins = [(at(false, 0), 21_000_000 * 100_000_000)];
    let many: Vec<_> = (0..64)
        .map(|n| (33_333_333_333_333 / (n as u64 + 1), taproot(n)))
        .collect();
    let (_, seen) = review(&psbt(&coins, &many));
    // And the totals, a warning because of the fee, and the question.
    assert_eq!(seen.len(), 64 + 3);
    // Everything there is, to one address.
    let (_, seen) = review(&psbt(&coins, &[(21_000_000 * 100_000_000, taproot(1))]));
    assert_eq!(seen[0].rows[0], "21000000.00000000 BTC");
}

#[test]
fn refusals_say_why() {
    let (_, done, seen) = play(&scene("refusals"));
    let home = seen
        .iter()
        .position(|s| s.title.starts_with("Wallet"))
        .unwrap();
    same_picture("refusals", &done.frames[home..]);
    let reasons = seen.iter().filter(|s| s.title == "Refused");
    let reasons: Vec<String> = reasons.map(|s| s.rows.join(" ").trim().into()).collect();
    assert_eq!(
        reasons,
        [
            "The file is not honest: a previous transaction is not the one that the input names.",
            "The file ends too early.",
            "This is not a PSBT file. Files in Base64 have to be decoded first.",
        ]
    );
}

#[test]
fn files_that_are_not_for_this_wallet() {
    for (name, reason) in [
        (
            "no-previous",
            "The file lacks the previous transaction of an input.",
        ),
        ("other-wallet", "An input is not from this wallet."),
    ] {
        let (card, done, seen) = play(&scene(name));
        same_picture(name, &done.frames[done.frames.len() - 2..]);
        let [.., refused, home] = &seen[..] else {
            panic!("too few frames");
        };
        assert_eq!(refused.rows.join(" ").trim(), reason);
        assert!(home.title.starts_with("Wallet"));
        assert_eq!(std::fs::read_dir(&card.0).unwrap().count(), 1);
    }
}

#[test]
fn cancelling_signs_nothing() {
    let (card, _, seen) = play(&scene("cancelled"));
    let refused = &seen[seen.len() - 2];
    assert_eq!(
        refused.rows.join(" ").trim(),
        "Rejected. Nothing is signed."
    );
    assert_eq!(std::fs::read_dir(&card.0).unwrap().count(), 1);
}

#[test]
fn files_on_the_card() {
    let (card, done, seen) = play(&scene("files"));
    let start = seen.iter().position(|s| s.title == "Which file?").unwrap();
    let end = seen.iter().rposition(|s| s.title == "Which file?").unwrap();
    same_picture("files", &done.frames[start..=end]);
    same_picture("saved-twice", &done.frames[done.frames.len() - 5..]);
    assert_eq!(seen[start].rows[0], "a-name-th..creen.psbt");
    // Saved twice, and no file was written over.
    let names = seen.iter().filter(|s| s.title == "Saved");
    let names: Vec<String> = names.map(|s| s.rows.concat()).collect();
    assert_eq!(names.len(), 2);
    assert_ne!(names[0], names[1]);
    assert_eq!(card.read(&names[0]), card.read(&names[1]));
}

#[test]
fn a_card_that_does_not_work() {
    let (_, done, seen) = play(&scene("no-file"));
    assert_eq!(
        seen[seen.len() - 2].rows.join(" ").trim(),
        "There is no PSBT file on the card. It must not be in a folder."
    );
    same_picture("no-file", &done.frames[done.frames.len() - 2..]);

    let (_, done, seen) = play(&scene("too-large"));
    same_picture("too-large", &done.frames[done.frames.len() - 1..]);
    assert_eq!(
        seen.last().unwrap().rows.join(" ").trim(),
        "The file is too large. This signer reads up to 160 KB."
    );

    // Nobody may write to this card. The signed file stays where it is, and can be saved elsewhere.
    let locked = Card::new(&[("a.psbt", &payment())]);
    let rights = |mode| {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&locked.0, std::fs::Permissions::from_mode(mode)).unwrap();
    };
    rights(0o500);
    let (_, seen) = locked.run(&format!(
        "{UNLOCK}enter\nenter\nenter 3\ntype y\nenter\nenter\n"
    ));
    rights(0o700);
    let [.., failed, again] = &seen[..] else {
        panic!("too few frames");
    };
    assert_eq!(
        failed.rows.join(" ").trim(),
        "Nobody may write to this card. Take another one, or show QR codes."
    );
    assert_eq!(again.title, "Signed");
}

#[test]
fn the_account_for_a_watching_wallet() {
    for (name, file, prefix) in [
        (
            "account",
            "watch-1ddb040f-0.txt",
            "wpkh([1ddb040f/84h/1h/0h]tpub",
        ),
        (
            "taproot-account",
            "tr-1ddb040f-0.txt",
            "tr([1ddb040f/86h/1h/0h]tpub",
        ),
    ] {
        let (card, done, seen) = play(&scene(name));
        let home = seen
            .iter()
            .position(|s| s.title.starts_with("Wallet"))
            .unwrap();
        same_picture(name, &done.frames[home..]);
        let text = String::from_utf8(card.read(file)).unwrap();
        assert!(text.starts_with(prefix), "{text}");
        assert_eq!(seen.iter().filter(|s| s.title == QR_CODE).count(), 1);
    }
}

#[test]
fn receiving_addresses() {
    let master = master();
    for taproot in [false, true] {
        let kind = if taproot { "down\n" } else { "" };
        let script = format!(
            "{UNLOCK}down 3\nenter\n{kind}enter\ntype 1\nenter\nshot zero\n\
             right\nshot next\nleft\nshot before\ntype i2147483648\nenter\nshot refused\n\
             cancel\ntype i2147483647\nenter\nshot largest\ntype q\nshot code\nenter\ncancel\n"
        );
        let (done, seen) = Card::new(&[]).run(&script);
        let shot = |name| {
            let (_, frame) = done.shots.iter().find(|(n, _)| n == name).unwrap();
            oxivault_signer_simulator::read(frame).unwrap()
        };
        let address = |index| {
            let address = receiving_address(&Secp256k1, &master, taproot, 1, index)
                .ok()
                .unwrap();
            std::str::from_utf8(address.as_bytes()).unwrap().to_owned()
        };
        for (name, index) in [
            ("zero", 0),
            ("next", 1),
            ("before", 0),
            ("largest", 2147483647),
        ] {
            let page = shot(name);
            assert_eq!(page.title, format!("Address {index}"));
            let expected = address(index);
            let groups = expected
                .as_bytes()
                .chunks(4)
                .map(|bytes| std::str::from_utf8(bytes).unwrap());
            assert!(page.rows[..4]
                .iter()
                .flat_map(|row| row.split_whitespace())
                .eq(groups));
            let purpose = if taproot { 86 } else { 84 };
            assert_eq!(
                page.rows[4..].concat(),
                format!("m/{purpose}h/1h/1h/0/{index}")
            );
        }
        let refused = shot("refused");
        assert_eq!(refused.title, "Address number");
        assert_eq!(refused.rows[1], "Number is too large");
        assert_eq!(
            shot("code").rows.concat().replace(' ', ""),
            address(2147483647)
        );
        assert_eq!(seen.last().unwrap().title, "Wallet 1ddb040f");
        let pictures: Vec<_> = done.shots.into_iter().map(|(_, frame)| frame).collect();
        same_picture(
            if taproot {
                "receiving-taproot"
            } else {
                "receiving-segwit"
            },
            &pictures,
        );
    }
}

#[test]
fn from_qr_codes_to_qr_codes() {
    let count = codes(&three_coins()).len();
    assert!(count > 2);
    let (card, done, seen) = play(&scene("codes"));
    let start = seen
        .iter()
        .position(|s| s.title.starts_with("Scan"))
        .unwrap();
    let end = seen.iter().rposition(|s| s.title == QR_CODE).unwrap();
    same_picture("codes", &done.frames[start..=end]);
    let read: Vec<&str> = seen[start..]
        .iter()
        .map_while(|s| s.title.starts_with("Scan").then_some(&s.rows[5][..]))
        .collect();
    let mut expected = vec![String::new()];
    expected.extend(
        [1, 1]
            .into_iter()
            .chain(2..count)
            .map(|n| format!("{n} of {count}")),
    );
    assert_eq!(read, expected);
    let shown = seen.iter().filter(|s| s.title == QR_CODE);
    let shown: Vec<String> = shown.map(|s| s.rows.join(" ").trim().into()).collect();
    let part = |n: usize| format!("Part {n} of 3  Enter");
    assert_eq!(shown, [1, 2, 3, 2, 1, 3].map(part));
    // The file is signed as if it had come from the card.
    assert_eq!(card.read("scanned-signed.psbt"), card.read("a-signed.psbt"));
}

#[test]
fn codes_that_do_not_belong_together() {
    let (_, done, seen) = play(&scene("wrong-codes"));
    let start = seen
        .iter()
        .position(|s| s.title.starts_with("Scan"))
        .unwrap();
    same_picture("wrong-codes", &done.frames[start..]);
    let reasons = seen.iter().filter(|s| s.title == "Refused");
    let reasons: Vec<String> = reasons.map(|s| s.rows.join(" ").trim().into()).collect();
    assert_eq!(
        reasons,
        [
            "This QR code is not a part of a file. The signer reads BBQr.",
            "This QR code belongs to another file. Start again with the first.",
        ]
    );
    // Nothing is left of the first part.
    let last = seen.iter().rfind(|s| s.title.starts_with("Scan")).unwrap();
    assert_eq!(last.rows[5], "");
}

#[test]
fn a_scanner_that_does_not_work() {
    let (_, done, seen) = play(&scene("bad-scanner"));
    let start = seen.iter().position(|s| s.title.starts_with("Scan"));
    let start = start.unwrap();
    same_picture("bad-scanner", &done.frames[start..]);
    // The parts that were good stay.
    let read = seen[start..].iter().map(|s| (s.warns, &s.rows[5][..]));
    let count = codes(&payment()).len();
    let (one, two) = (format!("1 of {count}"), format!("2 of {count}"));
    let expected = [
        (false, ""),
        (false, &one),
        (true, &one),
        (true, &one),
        (false, &two),
    ];
    assert_eq!(read.take(5).collect::<Vec<_>>(), expected);
    assert_eq!(seen[seen.len() - 2].title, "The scanner");
    // Everything else goes on.
    assert_eq!(seen[seen.len() - 1].title, "Wallet 1ddb040f");
}

#[test]
fn words_from_a_code_and_the_check_of_a_backup() {
    let (_, done, seen) = play(&scene("words-code"));
    same_picture("words-code", &done.frames[2..]);
    let said = |title: &str| -> Vec<String> {
        let pages = seen.iter().filter(|s| s.title == title);
        pages.map(|s| s.rows.join(" ").trim().into()).collect()
    };
    assert_eq!(
        said("Refused"),
        [
            "This is no code of 12 or 24 seed words. Show a Standard SeedQR.",
            "This QR code is not a part of a file. The signer reads BBQr.",
        ]
    );
    assert!(said("Scan the words")[2].ends_with("Only a Standard SeedQR can be read here."));
    // The words with their numbers, once.
    let words: Vec<_> = WORDS.split(' ').collect();
    for (title, from) in [("Words 1 to 6", 0), ("Words 7 to 12", 6)] {
        let pages = said(title);
        let shown = pages[0].split_ascii_whitespace();
        let expected = (from..from + 6).flat_map(|i| [(i + 1).to_string(), words[i].into()]);
        assert!(shown.eq(expected), "{pages:?}");
        assert_eq!(pages.len(), 1);
    }
    assert_eq!(
        said("The backup is right"),
        ["Open wallet 1ddb040f, backup 1ddb040f. Both have the same keys."]
    );
    let other = Master::from_words(&Secp256k1, WORDS.as_bytes(), b"TREZOR2");
    let other: String = other
        .ok()
        .unwrap()
        .fingerprint()
        .map(|b| format!("{b:02x}"))
        .concat();
    assert!(said("Not the same wallet")[0].starts_with(&format!(
        "Open wallet 1ddb040f, backup {other}. They are not the same."
    )));
    assert_eq!(seen.last().unwrap().title, "Wallet 1ddb040f");
    // A CompactSeedQR, though all its bytes are digits. The scanner of the Q does not give all bytes as they are.
    let card = Card::new(&[("compact", b"1234567890123456")]);
    let (_, seen) = card.run("enter\ndown\nenter\nscan compact\n");
    assert!(seen.iter().any(|page| page.title == "Refused"));
}

#[test]
fn five_minutes_without_a_key() {
    let (card, done, seen) = play(&scene("locked"));
    same_picture("locked", &done.frames[done.frames.len() - 3..]);
    let [.., scanning, locked, start] = &seen[..] else {
        panic!("too few frames");
    };
    assert_eq!(scanning.title, "Scan the QR codes");
    assert_eq!(locked.title, "Locked");
    assert_eq!(start.title, "Oxivault signer");
    // It stays locked, and does not end by itself.
    let (done, seen) = card.run("tick 1200\ntick 1200\ntick 1200\n");
    assert_eq!(titles(&seen), ["Oxivault signer", "Locked"]);
    assert_eq!(done.end, Some(End::Off));
}

#[test]
fn leaving() {
    let card = Card::new(&[]);
    // From the start, and with a wallet.
    let ends = [
        ("enter\ndown 3\nenter\n".into(), End::Update),
        ("enter\ndown 4\nenter\n".into(), End::Off),
        (format!("{UNLOCK}down 5\nenter\n"), End::Update),
        (format!("{UNLOCK}down 6\nenter\n"), End::Off),
    ];
    for (script, end) in ends {
        // Behind the end, this would stay in the script.
        let (done, _) = card.run(&(script + "shot behind"));
        assert_eq!(done.end, Some(end));
        assert!(done.shots.is_empty());
    }
    let (_, done, seen) = play(&scene("start"));
    same_picture("start", &done.frames[done.frames.len() - 2..]);
    assert_eq!(seen[seen.len() - 1].rows[0], "Type the words");
}

#[test]
fn open_save_and_reopen_a_shared_wallet() {
    use oxivault_signer_core::{descriptor_checksum, APPROVAL_MAGIC};

    let vector = include_str!("../../compare/data/shared-approval.txt");
    let mut fields = vector.lines();
    let name = fields.next().unwrap();
    let body = fields.next().unwrap();
    let code = fields.next().unwrap();
    let sum = descriptor_checksum(body.as_bytes()).unwrap();
    let text = format!("{body}#{}", std::str::from_utf8(&sum).unwrap());
    let card = Card::new(&[("list.wallet", text.as_bytes())]);
    let (_, seen) = card.run(&format!(
        "{UNLOCK}down 7\nenter\nenter 2\nenter 10\ntype y\nenter\ntype {name}\nenter 2\ncancel\n"
    ));
    let shown = titles(&seen);
    for title in [
        "Signer 1 (this device)",
        "Signer 3 tpub groups",
        "Approve shared wallet",
        "Saved",
    ] {
        assert!(shown.contains(&title), "{title}: {shown:?}");
    }
    let saved = card.read(&format!("wallet-{name}.approval"));
    let start = APPROVAL_MAGIC.len() + 1 + name.len();
    let expected: Vec<_> = code
        .as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect();
    assert_eq!(saved[start..start + 64], expected);
    let (_, reopened) = card.run(&format!(
        "{UNLOCK}down 7\nenter\nenter\ndown\nenter\ntype y\n"
    ));
    let summary = reopened
        .iter()
        .find(|page| page.title == "Saved approval")
        .unwrap();
    assert_eq!(
        &summary.rows[..4],
        [name, "2 of 3", "1ddb040f 4ba43603", "8dfc9b34"]
    );
    assert_eq!(reopened.last().unwrap().title, "Shared wallet 2 of 3");

    let (_, scanned) = card.run(&format!(
        "{UNLOCK}down 7\nenter\ndown\nenter\nscan list.wallet\nenter 10\ntype y\n"
    ));
    assert_eq!(scanned.last().unwrap().title, "Shared wallet 2 of 3");
    let (_, exported) = card.run(&format!("{UNLOCK}down 7\nenter\ndown 2\nenter 3\n"));
    assert_eq!(exported.last().unwrap().title, "Saved");
    let key = body
        .split_once('[')
        .unwrap()
        .1
        .split_once("/<0;1>/*")
        .unwrap()
        .0;
    assert_eq!(
        card.read("shared-1ddb040f-0.txt"),
        format!("[{key}").as_bytes()
    );
}
