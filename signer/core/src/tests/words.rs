//! Seed words on examples. `compare/tests/words.rs` has the official vectors.

extern crate std;
use std::string::String;
use std::vec::Vec;

use crate::word_list::WORDS;
use crate::{seed_from_words, Refusal};

/// `english.txt` is `bip-0039/english.txt` of the bips repository.
#[test]
fn the_official_list() {
    let official: Vec<u64> = include_str!("english.txt")
        .lines()
        .map(|word| word.bytes().fold(0, |n, letter| n << 8 | letter as u64))
        .collect();
    assert_eq!(WORDS.concat(), official);
}

fn twelve(last: &str) -> String {
    "abandon ".repeat(11) + last
}

fn refusal(words: &str, passphrase: &str) -> Option<Refusal> {
    seed_from_words(words.as_bytes(), passphrase.as_bytes()).err()
}

#[test]
fn only_allowed_sentences() {
    use Refusal::*;
    assert_eq!(refusal(&twelve("about"), ""), None);
    assert_eq!(refusal(&twelve("about"), " ~"), None);
    for (words, reason) in [
        (twelve("abandon"), WordChecksum),
        (twelve("About"), UnknownWord),
        (twelve("\0about"), UnknownWord),
        (twelve("about "), UnknownWord),
        (twelve(" about"), UnknownWord),
        // Its last eight letters are a word.
        (twelve("xabstract"), UnknownWord),
        (String::new(), UnknownWord),
        ("abandon ".repeat(8) + "about", WordCount),
        (twelve("about about"), WordCount),
        ("abandon ".repeat(24) + "art", WordCount),
    ] {
        assert_eq!(refusal(&words, ""), Some(reason), "{words}");
    }
    for passphrase in ["\t", "\x7f", "é", "\0"] {
        let reason = refusal(&twelve("about"), passphrase);
        assert_eq!(reason, Some(PassphraseCharacter));
    }
}
