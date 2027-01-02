//! Seed words against the `bip39` crate, on the official vectors and on random words.

use bip39::{Language, Mnemonic};
use bitcoin::hex::FromHex;
use oxivault_signer_core as core;

mod common;
use common::{name, Random, Tally};

#[test]
fn official_vectors() {
    let vectors: Vec<[String; 3]> =
        serde_json::from_str(include_str!("../data/bip39.json")).unwrap();
    assert_eq!(vectors.len(), 24);
    for [_, words, seed] in vectors {
        let ours = core::seed_from_words(words.as_bytes(), b"TREZOR").ok();
        assert_eq!(ours.unwrap()[..], Vec::<u8>::from_hex(&seed).unwrap()[..]);
    }
}

/// Compares one sentence, and gives the answer's name.
fn compare(words: &str, passphrase: &str) -> String {
    let ours = core::seed_from_words(words.as_bytes(), passphrase.as_bytes());
    let theirs = Mnemonic::parse_in_normalized(Language::English, words);
    match (ours, theirs) {
        (Ok(ours), Ok(theirs)) => {
            assert_eq!(ours, theirs.to_seed_normalized(passphrase), "{words}");
            "accepted".into()
        }
        (Err(ours), Err(_)) => name(ours),
        (ours, theirs) => panic!("{words}: {:?}, {theirs:?}", ours.map_err(name)),
    }
}

#[test]
fn random_words() {
    let list = Language::English.word_list();
    let mut random = Random(39);
    let mut tally = Tally::new();
    for _ in 0..3_000 {
        let entropy: Vec<u8> = (0..16 + 4 * random.below(5))
            .map(|_| random.next() as u8)
            .collect();
        let sentence = Mnemonic::from_entropy(&entropy).unwrap().to_string();
        let mut words: Vec<&str> = sentence.split(' ').collect();
        let place = random.below(words.len());
        match random.below(8) {
            0 | 1 => {}
            2 => words[place] = &words[place][1..],
            3 => words.push(list[random.below(2048)]),
            4 => {
                words.pop();
            }
            // One random word in the place of another, or of the last one, which has the checksum.
            5 => words[place] = list[random.below(2048)],
            _ => *words.last_mut().unwrap() = list[random.below(2048)],
        }
        let passphrase: String = (0..random.below(40))
            .map(|_| (0x20 + random.below(0x5f)) as u8 as char)
            .collect();
        *tally
            .entry(compare(&words.join(" "), &passphrase))
            .or_default() += 1;
    }
    println!("random words: {tally:?}");
    assert_eq!(tally.len(), 4, "every answer came up");
}

/// The words that are packed in an array, with one space between them.
fn sentence(packed: &[u64]) -> String {
    let words: Vec<String> = packed
        .iter()
        .map(|word| {
            word.to_be_bytes()
                .into_iter()
                .filter(|&byte| byte != 0)
                .map(char::from)
                .collect()
        })
        .collect();
    words.join(" ")
}

/// The words of a code, or the name of the refusal.
fn scan(code: &[u8]) -> Result<String, String> {
    let mut packed = [u64::MAX; 24];
    let count = core::words_from_code(code, &mut packed).map_err(name)?;
    assert!(packed[count..].iter().all(|word| *word == 0));
    let mut again = [0; 96];
    let length = core::code_from_words(&packed[..count], &mut again).map_err(name)?;
    assert!(
        code.len() < 48 || again[..length] == *code,
        "drawn as it was read"
    );
    Ok(sentence(&packed[..count]))
}

/// The examples of the SeedQR specification, in both formats. Some have bytes that readers of codes stumble on.
#[test]
fn seed_qr() {
    let vectors: Vec<[String; 3]> =
        serde_json::from_str(include_str!("../data/seedqr.json")).unwrap();
    assert_eq!(vectors.len(), 9);
    for [words, digits, entropy] in &vectors {
        assert_eq!(scan(digits.as_bytes()).as_ref(), Ok(words));
        assert_eq!(scan(&Vec::from_hex(entropy).unwrap()).as_ref(), Ok(words));
    }
    let digits = vectors[3][1].as_str();
    for (code, reason) in [
        (digits[1..].into(), "NoWordCode"),
        (digits[..44].into(), "NoWordCode"),
        (digits.replace("0733", "2048"), "NoWordCode"),
        (digits.replace("0733", "073a"), "NoWordCode"),
        (digits.replace("0733", "0734"), "WordChecksum"),
        // The first two words in the other order.
        (digits.replace("07331895", "18950733"), "WordChecksum"),
    ] {
        assert_eq!(scan(code.as_bytes()), Err(reason.into()), "{code}");
    }
}

fn dice_sentence(throws: &[u8], length: core::DiceLength) -> Result<String, core::DiceRefusal> {
    let mut packed = [u64::MAX; 24];
    let result = core::words_from_dice(throws, length, &mut packed);
    if result.is_err() {
        assert_eq!(packed, [0; 24]);
    }
    result?;
    assert!(packed[length.word_count()..].iter().all(|word| *word == 0));
    Ok(sentence(&packed[..length.word_count()]))
}

fn independent_dice(throws: &[u8], bytes: usize) -> Mnemonic {
    use sha2::{Digest, Sha256};
    Mnemonic::from_entropy(&Sha256::digest(throws)[..bytes]).unwrap()
}

#[test]
fn published_dice_example() {
    // The reference calculation has no minimum. The signer refuses these six throws.
    // https://coldcard.com/docs/verifying-dice-roll-math/#verify-dice-rolls-only
    assert_eq!(
        independent_dice(b"123456", 32).to_string(),
        "mirror reject rookie talk pudding throw happy era myth already payment own \
         sentence push head sting video explain letter bomb casual hotel rather garment"
    );
    assert_eq!(
        independent_dice(b"123456", 16).to_string(),
        "mirror reject rookie talk pudding throw happy era myth already payment owner"
    );
    assert!(matches!(
        dice_sentence(b"123456", core::DiceLength::Twelve),
        Err(core::DiceRefusal::TooFew)
    ));
}

#[test]
fn dice_checks_and_comparison() {
    use core::DiceLength::{Twelve, TwentyFour};
    use core::DiceRefusal;
    let fixture = include_str!("../data/dice.txt").trim_end().as_bytes();
    assert_eq!(fixture.len(), core::MAX_THROWS);
    let mut random = Random(50);
    for (length, minimum, bytes) in [(Twelve, 50, 16), (TwentyFour, 99, 32)] {
        assert_eq!(length.minimum(), minimum);
        assert!(matches!(
            dice_sentence(&fixture[..minimum - 1], length),
            Err(DiceRefusal::TooFew)
        ));
        assert!(matches!(
            dice_sentence(&[b'2'; core::MAX_THROWS + 1], length),
            Err(DiceRefusal::TooMany)
        ));
        for bad in [
            vec![b'4'; minimum],
            b"123456".repeat(minimum)[..minimum].to_vec(),
        ] {
            assert!(matches!(
                dice_sentence(&bad, length),
                Err(DiceRefusal::BadDice)
            ));
        }
        let two_faces: Vec<_> = fixture[..minimum].iter().map(|b| b'1' + b % 2).collect();
        assert!(matches!(
            dice_sentence(&two_faces, length),
            Err(DiceRefusal::BadDice)
        ));
        let mut not_dice = fixture[..minimum].to_vec();
        not_dice[minimum - 1] = 6;
        assert!(matches!(
            dice_sentence(&not_dice, length),
            Err(DiceRefusal::InvalidThrow)
        ));
        for throws in [
            &fixture[..minimum],
            fixture,
            &fixture
                .iter()
                .copied()
                .filter(|b| *b != b'6')
                .take(minimum)
                .collect::<Vec<_>>(),
        ] {
            let theirs = independent_dice(throws, bytes);
            let ours = dice_sentence(throws, length).ok().expect("valid fixture");
            assert_eq!(ours, theirs.to_string());
            assert_eq!(
                core::seed_from_words(ours.as_bytes(), b"throwaway").ok(),
                Some(theirs.to_seed("throwaway"))
            );
        }
        for count in minimum..=fixture.len() {
            let throws: Vec<_> = (0..count).map(|_| b'1' + random.below(6) as u8).collect();
            assert_eq!(
                dice_sentence(&throws, length)
                    .ok()
                    .expect("valid test throws"),
                independent_dice(&throws, bytes).to_string()
            );
        }
    }
}
