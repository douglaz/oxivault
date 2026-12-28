//! Files that come as a series of QR codes: in any order, repeated, damaged, mixed from two files, and with
//! wrong counts. The rules of the format are written here once more, over sets of parts instead of one memory.

use crate::input::Input;
use miniz_oxide::deflate::compress_to_vec;
use miniz_oxide::inflate::decompress_to_vec_with_limit;
use oxivault_signer_core::{Joiner, Refusal, Splitter, MAX_JOINED};
use oxivault_signer_screen::{joined, reason, Painter, Unpacker, LARGEST, SIZES};
use std::cell::RefCell;
use std::collections::BTreeMap;

const DIGITS: &[u8; 36] = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
const BASE_32: &[u8; 32] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567";
const MOST_PARTS: usize = 1295;
/// So many letters in one run, which is more than two of the largest files.
const MOST_LETTERS: usize = 600_000;

/// The parts that belong together, as they have come so far.
#[derive(Default)]
pub struct Parts {
    kind: u8,
    total: usize,
    parts: BTreeMap<usize, Vec<u8>>,
}

impl Parts {
    /// Takes one more code, or says why not. A refused code changes nothing.
    pub fn add(&mut self, text: &[u8]) -> Result<(), Refusal> {
        let [b'B', b'$', kind @ (b'H' | b'2' | b'Z'), what, a, b, c, d, letters @ ..] = text else {
            return Err(Refusal::NotBbqr);
        };
        if *what != b'P' {
            return Err(Refusal::CodeNotPsbt);
        }
        let digit = |letter: &u8| DIGITS.iter().position(|digit| digit == letter);
        let number = |high, low| Some(digit(high)? * 36 + digit(low)?);
        let (Some(total), Some(index)) = (number(a, b), number(c, d)) else {
            return Err(Refusal::NotBbqr);
        };
        if total > MOST_PARTS || index >= total {
            return Err(Refusal::NotBbqr);
        }
        let data = decode(*kind, letters).ok_or(Refusal::CodeDamaged)?;
        if self.total != 0 && (self.total, self.kind) != (total, *kind) {
            return Err(Refusal::CodeOfOtherFile);
        }
        if self.parts.get(&index).is_some_and(|part| *part != data) {
            return Err(Refusal::CodeOfOtherFile);
        }
        // All parts are as long as each other, but the last one may be shorter. The earlier ones keep to
        // it, so one of them speaks for all.
        let is_last = index + 1 == total;
        let last = self.parts.get(&(total - 1)).map_or(0, Vec::len);
        let other = self
            .parts
            .range(..total - 1)
            .next()
            .map(|(_, part)| part.len());
        let right = match other {
            Some(size) if is_last => data.len() <= size,
            Some(size) => data.len() == size,
            None => is_last || data.len() >= last,
        };
        if !right {
            return Err(Refusal::CodeOfOtherFile);
        }
        if !is_last && data.len() * total > MAX_JOINED {
            return Err(Refusal::CodesTooLarge);
        }
        (self.kind, self.total) = (*kind, total);
        self.parts.insert(index, data);
        Ok(())
    }

    pub fn is_packed(&self) -> bool {
        self.kind == b'Z'
    }

    pub fn file(&self) -> Option<Vec<u8>> {
        let whole = self.total != 0 && self.parts.len() == self.total;
        whole.then(|| self.parts.values().flatten().copied().collect())
    }
}

/// The letters as a row of bits. What is left behind the last byte must be zero and less than a letter.
fn decode(kind: u8, letters: &[u8]) -> Option<Vec<u8>> {
    if letters.is_empty() || letters.len() > 4296 {
        return None;
    }
    let (alphabet, width): (&[u8], _) = if kind == b'H' {
        (&DIGITS[..16], 4)
    } else {
        (BASE_32, 5)
    };
    let mut value = [None; 256];
    for (digit, letter) in alphabet.iter().enumerate() {
        value[*letter as usize] = Some(digit as u32);
    }
    let (mut bytes, mut bits, mut count) = (Vec::new(), 0, 0);
    for letter in letters {
        bits = bits << width | value[*letter as usize]?;
        count += width;
        if count >= 8 {
            count -= 8;
            bytes.push((bits >> count) as u8);
            bits &= (1 << count) - 1;
        }
    }
    (!bytes.is_empty() && count < width && bits == 0).then_some(bytes)
}

fn encode(kind: u8, data: &[u8]) -> Vec<u8> {
    let (alphabet, width): (&[u8], _) = if kind == b'H' {
        (&DIGITS[..16], 4)
    } else {
        (BASE_32, 5)
    };
    let bits: Vec<u8> = data
        .iter()
        .flat_map(|byte| (0..8).rev().map(move |bit| byte >> bit & 1))
        .collect();
    let value = |bits: &[u8]| {
        (0..width).fold(0, |value, bit| {
            value << 1 | bits.get(bit).copied().unwrap_or(0)
        })
    };
    bits.chunks(width)
        .map(|bits| alphabet[value(bits) as usize])
        .collect()
}

/// A series as an honest program makes it, if the choices are honest.
struct Series {
    codes: Vec<Vec<u8>>,
    file: Vec<u8>,
    /// What the codes carry: the file, or the packed file.
    sent: Vec<u8>,
}

fn series(input: &mut Input) -> Series {
    let kind = b"2HZ"[input.below(3)];
    let length = match input.below(16) {
        0..8 => 1 + input.below(256),
        8..14 => 1 + input.below(5000),
        14 => 1 + input.below(LARGEST),
        // The border of the memory.
        _ => LARGEST - 8 + input.below(16),
    };
    let seed = 1 + input.byte() as usize;
    // Some of it can be packed, and some cannot.
    let file: Vec<u8> = (0..length)
        .map(|i| (i.wrapping_mul(i / seed + seed) >> 5) as u8)
        .collect();
    let sent = if kind == b'Z' {
        compress_to_vec(&file, 6)
    } else {
        file.clone()
    };
    let most = if kind == b'H' { 2144 } else { 2680 };
    let wanted = 5 * (1 + input.below(most / 5));
    let size = wanted.max(sent.len().div_ceil(MOST_PARTS).next_multiple_of(5));
    let total = sent.len().div_ceil(size);
    let digits = |number: usize| [DIGITS[number / 36], DIGITS[number % 36]];
    let code = |(index, part): (usize, &[u8])| {
        [
            &[b'B', b'$', kind, b'P'][..],
            &digits(total),
            &digits(index),
            &encode(kind, part),
        ]
        .concat()
    };
    Series {
        codes: sent.chunks(size).enumerate().map(code).collect(),
        file,
        sent,
    }
}

struct Room {
    joiner: Box<Joiner>,
    unpacker: Box<Unpacker>,
    painter: Box<Painter>,
}

thread_local! {
    /// Used again and again, as on the device.
    static ROOM: RefCell<Room> = RefCell::new(Room {
        joiner: Box::new(Joiner::new()),
        unpacker: Box::new(Unpacker::new()),
        painter: Box::new({
            let mut painter = Painter::new();
            painter.hurry();
            painter
        }),
    });
}

pub fn run(bytes: &[u8]) {
    ROOM.with_borrow_mut(|room| play(&mut Input::new(bytes), room));
}

fn play(input: &mut Input, room: &mut Room) {
    let all = [series(input), series(input)];
    // What was in the memory before must not matter.
    room.joiner.lend().fill(input.byte());
    let mut parts = Parts::default();
    let mut left = MOST_LETTERS;
    while !input.is_empty() && left > 0 {
        let choice = input.byte();
        let seen = parts.parts.len();
        let codes = &all[(choice >> 7) as usize].codes;
        let first = input.below(codes.len());
        let changed = match choice % 8 {
            // The whole series, from anywhere, by steps.
            0..=2 => {
                let step = 1 + input.below(4);
                for i in 0..codes.len() {
                    let code = &codes[(first + i * step) % codes.len()];
                    give(room, &mut parts, code);
                    left = left.saturating_sub(code.len());
                }
                None
            }
            3 => Some(codes[first].clone()),
            4 => {
                let mut code = codes[first].clone();
                let place = input.below(code.len());
                // Mostly a letter that may be there.
                let other = input.byte();
                code[place] = if other < 128 {
                    code[other as usize % code.len()]
                } else {
                    other & 127
                };
                Some(code)
            }
            // Another length, or the data of a part of any file.
            5 => {
                let mut code = codes[first].clone();
                if input.flag() {
                    let others = &all[input.below(2)].codes;
                    let other = &others[input.below(others.len())];
                    code.splice(8.., other[8..].iter().copied());
                } else {
                    code.truncate(input.below(code.len() + 1));
                    code.extend(input.bytes(3));
                }
                Some(code)
            }
            6 => {
                let count = input.byte() as usize;
                Some(input.bytes(count).to_vec())
            }
            _ => {
                room.joiner.clear();
                parts = Parts::default();
                None
            }
        };
        if let Some(code) = changed {
            left = left.saturating_sub(code.len().max(100));
            give(room, &mut parts, &code);
        }
        // Often the last code changed nothing.
        if parts.parts.len() != seen {
            finish(room, &parts, &all);
        }
    }
    split(room, &all[0].file, input.flag());
}

/// The same code for the signer and for the rules.
fn give(room: &mut Room, parts: &mut Parts, code: &[u8]) {
    let expected = parts.add(code);
    let given = room.joiner.add(code);
    assert_eq!(
        given.map_err(reason),
        expected.map_err(reason),
        "{}",
        String::from_utf8_lossy(code)
    );
    assert_eq!(room.joiner.total(), parts.total);
    assert_eq!(room.joiner.missing(), parts.total - parts.parts.len());
}

/// Whether the signer has a file exactly when the parts make one, and the same one.
fn finish(room: &mut Room, parts: &Parts, all: &[Series; 2]) {
    let file = parts.file();
    assert!(
        room.joiner.joined() == file.as_deref(),
        "not what the parts make"
    );
    if file.is_none() {
        let result = joined(&room.joiner, &mut room.unpacker, &mut []);
        assert!(result.is_none(), "a file without all its parts");
        return;
    }
    let mut results = [0x5a, 0xa5].map(|fill| {
        let mut memory = vec![fill; LARGEST];
        let result = joined(&room.joiner, &mut room.unpacker, &mut memory)?;
        // Behind the file nothing changes, if there is one.
        if let Ok(length) = result {
            assert!(
                memory[length..].iter().all(|byte| *byte == fill),
                "written behind the file"
            );
            memory.truncate(length);
        }
        Some(result.map(|_| memory))
    });
    assert!(
        results[0] == results[1],
        "the file depends on what was in the memory"
    );
    let (result, file) = match (results[0].take(), file) {
        (Some(result), Some(file)) => (result, file),
        _ => panic!("all parts, and no file"),
    };
    if parts.kind != b'Z' {
        let expected = if file.len() > LARGEST {
            Err(Refusal::CodesTooLarge)
        } else {
            Ok(file)
        };
        assert!(result == expected, "another file than the parts make");
        return;
    }
    match (result, decompress_to_vec_with_limit(&file, LARGEST)) {
        (Ok(file), Ok(expected)) => assert!(file == expected, "unpacked to something else"),
        // The library's own function does not say when something follows the end.
        (Err(_), Ok(_)) => {
            let honest = all
                .iter()
                .any(|series| series.file.len() <= LARGEST && series.sent == file);
            assert!(!honest, "an honest file does not unpack");
        }
        (Ok(_), Err(_)) => panic!("unpacked what the library refuses"),
        (Err(_), Err(_)) => {}
    }
}

/// What the signer sends must come back, and fit in the codes that it draws.
fn split(room: &mut Room, file: &[u8], large: bool) {
    let size = SIZES[large as usize];
    let Ok(splitter) = Splitter::new(file, size.letters) else {
        panic!("too large for the codes")
    };
    room.joiner.clear();
    let mut parts = Parts::default();
    let mut text = vec![0; size.letters];
    for index in 0..splitter.total() {
        let Ok(length) = splitter.part(index, &mut text) else {
            panic!("no such part")
        };
        give(room, &mut parts, &text[..length]);
        // Drawing is slow, and the same for every part but the last.
        if index == 0 || index + 1 == splitter.total() {
            assert!(
                room.painter.part(&splitter, index, size).is_ok(),
                "no room in the code"
            );
        }
    }
    assert!(
        parts.file().as_deref() == Some(file),
        "another file came back"
    );
    assert!(room.joiner.joined() == Some(file));
}
