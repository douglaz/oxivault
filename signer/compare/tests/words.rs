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
