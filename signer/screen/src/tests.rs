extern crate std;

use crate::app::file_error;
use crate::codes::joined;
use crate::ui::wrap;
use crate::{psbt_name, reason, wallet_text, File, FileError, Files, Name, Unpacker, LARGEST};
use oxivault_signer_core::{Joiner, Refusal, Splitter};
use std::boxed::Box;
use std::vec;
use std::vec::Vec;

/// The sentences are taken from the source, so that none is left out.
#[test]
fn every_message_fits_on_a_screen() {
    let reasons: Vec<&str> = include_str!("reason.rs")
        .split('"')
        .skip(1)
        .step_by(2)
        .collect();
    assert!(reasons.len() > 30 && reasons.contains(&reason(Refusal::Rejected)));
    let errors = [
        FileError::Exists,
        FileError::TooLarge,
        FileError::Missing,
        FileError::Changed,
        FileError::Format,
        FileError::OnlyReading,
        FileError::TableTooLarge,
        FileError::Locked,
        FileError::Full,
        FileError::Broken,
        FileError::NotWritten,
    ];
    let limit = std::format!("up to {} KB", LARGEST / 1024);
    for text in [
        reason(Refusal::CodesTooLarge),
        file_error(FileError::TooLarge),
    ] {
        assert!(text.contains(&limit));
    }
    for text in reasons.into_iter().chain(errors.map(file_error)) {
        // It panics if something is left over.
        let rows = wrap(text);
        let letters = |text: &[u8]| text.iter().filter(|b| **b != b' ').count();
        let shown: usize = rows.iter().map(|row| letters(row)).sum();
        assert_eq!(letters(text.as_bytes()), shown, "{text}");
    }
}

/// The texts of the QR codes of a file that is packed already.
fn packed_codes(packed: &[u8]) -> Vec<Vec<u8>> {
    let splitter = Splitter::new(packed, 60).ok().unwrap();
    let texts = (0..splitter.total()).map(|i| {
        let mut text = vec![0; 60];
        let length = splitter.part(i, &mut text).ok().unwrap();
        text.truncate(length);
        text[2] = b'Z';
        text
    });
    texts.collect()
}

fn read(
    (joiner, unpacker): &mut (Box<Joiner>, Unpacker),
    texts: &[Vec<u8>],
    memory: &mut [u8],
) -> Result<usize, &'static str> {
    joiner.clear();
    for text in texts {
        assert!(joined(joiner, unpacker, memory).is_none());
        joiner.add(text).map_err(reason)?;
    }
    joined(joiner, unpacker, memory)
        .expect("all parts are here")
        .map_err(reason)
}

#[test]
fn unpacking() {
    let file: Vec<u8> = (0..3000u32).map(|i| (i * i / 700) as u8).collect();
    let packed = miniz_oxide::deflate::compress_to_vec(&file, 9);
    let mut codes = (Box::new(Joiner::new()), Unpacker::new());
    let texts = packed_codes(&packed);
    let mut memory = vec![0; 3000];
    assert_eq!(read(&mut codes, &texts, &mut memory), Ok(3000));
    assert_eq!(memory, file);

    // One byte too few: nothing is written behind the end, because there is nothing.
    let result = read(&mut codes, &texts, &mut memory[..2999]);
    assert_eq!(result, Err(reason(Refusal::CodesTooLarge)));
    // A small series that would fill any memory.
    let bomb = miniz_oxide::deflate::compress_to_vec(&vec![0; 1 << 24], 9);
    let result = read(&mut codes, &packed_codes(&bomb), &mut memory);
    assert_eq!(result, Err(reason(Refusal::CodesTooLarge)));

    // Cut off, something behind the end, no such block, and the header of zlib that BBQr leaves out.
    let zlib = miniz_oxide::deflate::compress_to_vec_zlib(&file, 9);
    let more = [&packed[..], &[0]].concat();
    for bad in [&packed[..packed.len() - 1], &more, &[0xff; 9], &zlib] {
        let result = read(&mut codes, &packed_codes(bad), &mut memory);
        assert_eq!(result, Err(reason(Refusal::CodeDamaged)));
    }
    // And after all this a good one again.
    assert_eq!(read(&mut codes, &texts, &mut memory), Ok(3000));
}

fn name(text: &str) -> Option<std::string::String> {
    psbt_name(text.chars()).map(|n| std::str::from_utf8(n.as_bytes()).unwrap().into())
}

#[test]
fn names_of_files() {
    for good in ["a.psbt", "LUNCH.PSBT", "two words.psbt"] {
        assert_eq!(name(good).as_deref(), Some(good));
    }
    for bad in [
        "",
        "psbt",
        ".psbt",
        "a.psb",
        "a.psbt.txt",
        "._a.psbt",
        "apsbt",
    ] {
        assert_eq!(name(bad), None, "{bad}");
    }
    assert_eq!(name("caf\u{e9}.psbt").unwrap(), "caf?.psbt");
    // The longest name that is there in full, and one letter more.
    let full = std::format!("{}.psbt", "x".repeat(59));
    assert_eq!(name(&full).unwrap(), full);
    let long = std::format!("{}-end-of-it.psbt", "x".repeat(50));
    let short = std::format!("{}..x-end-of-it.psbt", "x".repeat(46));
    assert_eq!((long.len(), name(&long).unwrap()), (65, short));
}

#[test]
fn the_list_has_the_first_names() {
    let file = |n: u32| File {
        name: Name::of(&[std::format!("{n:04}").as_bytes()]).unwrap(),
        place: n,
    };
    let places = |files: &Files| -> Vec<u32> { files.all().iter().map(|f| f.place).collect() };
    let mut files = Files::new();
    // In an order that has nothing to do with the names: 7 and 101 have no common factor.
    for i in 0..101 {
        files.add(file(7 * i % 101));
        assert_eq!(files.more(), i >= 64);
    }
    assert_eq!(places(&files), (0..64).collect::<Vec<_>>());
    files.clear();
    assert!(files.all().is_empty() && !files.more());
    // Two files that look alike stay in the order of the card.
    for place in [3, 1, 2] {
        files.add(File { place, ..file(5) });
    }
    assert_eq!(places(&files), [3, 1, 2]);
}

#[test]
fn the_descriptor_in_a_file_of_sparrow() {
    let file = |second: &str, end: &str| {
        [
            "# Receive and change descriptor:",
            "wsh(a/<0;1>/*)#1",
            "",
            "",
            "# Receive descriptor:",
            second,
            "",
            "# Change descriptor with no <0;1>:",
            "wsh(a/1/*)#3",
            "",
        ]
        .join(end)
    };
    for end in ["\n", "\r\n"] {
        assert_eq!(
            wallet_text(file("wsh(a/0/*)#2", end).as_bytes()),
            b"wsh(a/<0;1>/*)#1"
        );
    }
    // Two lists in one file, or none: the core gets everything, and refuses it.
    for text in [
        &*file("wsh(b/<0;1>/*)#2", "\n"),
        "wsh(a/0/*)#2\nwsh(a/1/*)#3",
        "# <0;1>",
        "",
    ] {
        assert_eq!(wallet_text(text.as_bytes()), text.trim().as_bytes());
    }
    assert_eq!(wallet_text(b" wsh(a/<0;1>/*)#1\r\n"), b"wsh(a/<0;1>/*)#1");
}
