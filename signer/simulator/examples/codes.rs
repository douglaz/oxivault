//! What `../../scripts/codes.py` asks of the signer, one question in each line:
//!
//! ```text
//! split LETTERS HEX     the texts of the QR codes of a file, for codes that hold so many letters
//! join TEXT TEXT...     the file, as "file HEX", or "missing N", or "refused REASON"
//! samples FOLDER        writes a small and a large PSBT file
//! ```

#[path = "../tests/common/mod.rs"]
mod common;

use common::*;
use oxivault_signer_core::{Joiner, Splitter, MAX_INPUTS};
use oxivault_signer_screen::{joined, reason, Unpacker};
use std::io::{stdin, stdout, Write};

fn split(letters: &str, file: &[u8]) -> String {
    let splitter = Splitter::new(file, letters.parse().unwrap());
    let splitter = match splitter {
        Ok(splitter) => splitter,
        Err(refusal) => return format!("refused {}", reason(refusal)),
    };
    let texts = (0..splitter.total()).map(|i| {
        let mut text = [0; 4296];
        let length = splitter.part(i, &mut text).ok().unwrap();
        String::from_utf8(text[..length].to_vec()).unwrap()
    });
    texts.collect::<Vec<_>>().join(" ")
}

fn join(joiner: &mut Joiner, unpacker: &mut Unpacker, memory: &mut [u8], texts: &str) -> String {
    joiner.clear();
    for text in texts.split(' ') {
        if let Err(refusal) = joiner.add(text.as_bytes()) {
            return format!("refused {}", reason(refusal));
        }
    }
    match joined(joiner, unpacker, memory) {
        Some(Ok(length)) => {
            let digits = memory[..length].iter().map(|b| format!("{b:02x}"));
            format!("file {}", digits.collect::<String>())
        }
        Some(Err(refusal)) => format!("refused {}", reason(refusal)),
        None => format!("missing {}", joiner.missing()),
    }
}

fn samples(folder: &str) {
    std::fs::write(format!("{folder}/small.psbt"), payment()).unwrap();
    let coins: Vec<_> = (0..MAX_INPUTS as u32)
        .map(|i| (at(false, i), 1_000_000))
        .collect();
    let file = psbt(&coins, &[(coins.len() as u64 * 1_000_000 - 10_000, shop())]);
    std::fs::write(format!("{folder}/large.psbt"), file).unwrap();
}

fn main() {
    let mut joiner = Box::new(Joiner::new());
    let mut unpacker = Unpacker::new();
    let mut memory = vec![0; 1 << 20];
    for line in stdin().lines() {
        let line = line.unwrap();
        let (word, rest) = line.split_once(' ').unwrap();
        let answer = match word {
            "split" => {
                let (letters, digits) = rest.split_once(' ').unwrap();
                let bytes = (0..digits.len() / 2)
                    .map(|i| u8::from_str_radix(&digits[2 * i..2 * i + 2], 16).unwrap());
                split(letters, &bytes.collect::<Vec<u8>>())
            }
            "join" => join(&mut joiner, &mut unpacker, &mut memory, rest),
            "samples" => {
                samples(rest);
                "written".into()
            }
            _ => panic!("unknown word"),
        };
        println!("{answer}");
        stdout().flush().unwrap();
    }
}
