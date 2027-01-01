//! Seed words (BIP-39).
//!
//! These handle secrets. Finding a word looks at the whole list. But whether the words are refused,
//! and why, does depend on them.

// The translator has no model for what Clippy would rather see.
#![allow(
    clippy::manual_is_multiple_of,
    clippy::manual_range_contains,
    clippy::needless_range_loop
)]

use crate::hash::sha256;
use crate::hmac::pbkdf2_hmac_sha512;
use crate::refusal::Refusal;
use crate::word_list::WORDS;

/// Each word stands for a number of this many bits.
const BITS: u32 = 11;

/// The words that have been read so far, from a sentence or from a code.
pub(crate) struct Reading {
    /// The letters of the word that is being read, as in [`WORDS`].
    word: u64,
    /// How many words were read before it.
    words: usize,
    /// The bits of these words, but for the last 1 to 8.
    pub(crate) entropy: [u8; 32],
    pub(crate) filled: usize,
    /// Those last bits, and how many there are.
    waiting: u32,
    bits: u32,
}

impl Reading {
    pub(crate) fn new() -> Self {
        Reading {
            word: 0,
            words: 0,
            entropy: [0; 32],
            filled: 0,
            waiting: 0,
            bits: 0,
        }
    }

    /// Adds a letter to the word. No word has a zero byte or more than 8 letters, and `u64::MAX` is no
    /// word.
    fn letter(&mut self, byte: u8) {
        self.word = if byte == 0 || self.word >> 56 != 0 {
            u64::MAX
        } else {
            self.word << 8 | byte as u64
        };
    }

    /// Ends the word, and adds it to the words before.
    fn end_word(&mut self) -> Result<(), Refusal> {
        let number = match find(self.word) {
            Some(number) => number,
            None => return Err(Refusal::UnknownWord),
        };
        if self.words == 24 {
            return Err(Refusal::WordCount);
        }
        self.word = 0;
        self.add(number);
        Ok(())
    }

    /// Adds the bits of the next word's number to those of the words before. There is room for 24.
    pub(crate) fn add(&mut self, number: usize) {
        self.words += 1;
        self.waiting = self.waiting << BITS | number as u32;
        self.bits += BITS;
        while self.bits > 8 {
            self.bits -= 8;
            self.entropy[self.filled] = (self.waiting >> self.bits) as u8;
            self.filled += 1;
            self.waiting %= 1 << self.bits;
        }
    }

    fn read(&mut self, sentence: &[u8]) -> Result<(), Refusal> {
        for &byte in sentence {
            if byte == b' ' {
                self.end_word()?;
            } else {
                self.letter(byte);
            }
        }
        Ok(())
    }
}

/// The number of a word in the list.
pub(crate) fn find(word: u64) -> Option<usize> {
    let mut found = None;
    for i in 0..2048 {
        if WORDS[i / 32][i % 32] == word {
            found = Some(i);
        }
    }
    found
}

/// Checks that there are 12, 15, 18, 21 or 24 words, and that the last bits are the checksum of the
/// others.
pub(crate) fn check_end(reading: &Reading) -> Result<(), Refusal> {
    if reading.words < 12 || reading.words % 3 != 0 {
        return Err(Refusal::WordCount);
    }
    let hash = sha256(&reading.entropy[..reading.filled]);
    if (hash[0] >> (8 - reading.bits)) as u32 != reading.waiting {
        return Err(Refusal::WordChecksum);
    }
    Ok(())
}

/// Checks words of the list with one space between them.
fn check(sentence: &[u8]) -> Result<(), Refusal> {
    let mut reading = Reading::new();
    reading.read(sentence)?;
    reading.end_word()?;
    check_end(&reading)
}

/// Printable ASCII. BIP-39 allows every character, but others can be written in more than one way.
fn check_passphrase(passphrase: &[u8]) -> Result<(), Refusal> {
    for &byte in passphrase {
        if byte < 0x20 || byte > 0x7e {
            return Err(Refusal::PassphraseCharacter);
        }
    }
    Ok(())
}

/// The seed of a wallet, from its words with one space between them and a passphrase that may be empty.
pub fn seed_from_words(sentence: &[u8], passphrase: &[u8]) -> Result<[u8; 64], Refusal> {
    check(sentence)?;
    check_passphrase(passphrase)?;
    Ok(pbkdf2_hmac_sha512(sentence, b"mnemonic", passphrase, 2048))
}
