//! Files for the simulator to sign, and a card to put them on.
#![allow(dead_code)]

pub mod scenes;

use oxivault_signer_core::{hash160, hash256, Answer, Key, KeyPath, Master, Psbt, Review, Session};
use oxivault_signer_core::{Text, WalletKey};
use oxivault_signer_curve::Secp256k1;
use oxivault_signer_simulator::{events, read, sheet, Seen, Simulator};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

/// From the test vectors of BIP-39. Everybody knows these words.
pub const WORDS: &str =
    "legal winner thank year wave sausage worth useful legal winner thank yellow";
/// The same words as a Standard SeedQR: four digits for each, which count from 0.
pub const WORDS_CODE: &[u8] = b"101920151790203919831533203119191019201517902040";
/// The keys for these words, with the passphrase of the test vectors. Four letters are enough for every
/// word.
pub const UNLOCK: &str = "enter
enter
type lega
enter
type winn
enter
type than
enter
type year
enter
type wave
enter
type saus
enter
type wort
enter
type usef
enter
type lega
enter
type winn
enter
type than
enter
type yell
enter
enter
type TREZOR
enter
";

pub fn master() -> Master {
    Master::from_words(&Secp256k1, WORDS.as_bytes(), b"TREZOR")
        .ok()
        .unwrap()
}

pub fn at(change: bool, index: u32) -> KeyPath {
    KeyPath {
        taproot: false,
        account: 0,
        change,
        index,
    }
}

/// Where an output goes.
#[derive(Clone)]
pub enum To {
    Script(Vec<u8>),
    /// An address of the wallet, and the file says so.
    Own(KeyPath),
}

pub fn shop() -> To {
    To::Script([&[0, 20][..], &[0xbb; 20]].concat())
}

/// The longest addresses: 62 characters.
pub fn taproot(n: u8) -> To {
    To::Script([&[0x51, 32][..], &[n; 32]].concat())
}

fn number(n: usize) -> Vec<u8> {
    match n {
        0..=0xfc => vec![n as u8],
        _ => [&[0xfd], &(n as u16).to_le_bytes()[..]].concat(),
    }
}

fn field(key: &[u8], value: &[u8]) -> Vec<u8> {
    [&number(key.len()), key, &number(value.len()), value].concat()
}

fn transaction(inputs: &[([u8; 32], u32)], outputs: &[(u64, Vec<u8>)]) -> Vec<u8> {
    let mut tx = [&[2, 0, 0, 0], &number(inputs.len())[..]].concat();
    for (id, index) in inputs {
        tx.extend([&id[..], &index.to_le_bytes(), &[0, 0xfd, 0xff, 0xff, 0xff]].concat());
    }
    tx.extend(number(outputs.len()));
    for (amount, script) in outputs {
        tx.extend([&amount.to_le_bytes()[..], &number(script.len()), script].concat());
    }
    tx.extend([0; 4]);
    tx
}

/// A PSBT file that spends these coins of the wallet, each from a transaction of its own.
pub fn psbt(coins: &[(KeyPath, u64)], outputs: &[(u64, To)]) -> Vec<u8> {
    psbt_among(0, coins, outputs)
}

/// The same, where each of those transactions paid so many others too, as those of an exchange do.
pub fn psbt_among(others: usize, coins: &[(KeyPath, u64)], outputs: &[(u64, To)]) -> Vec<u8> {
    psbt_filled(others, 0, false, coins, outputs)
}

/// The file that keeps the signer busy for the longest time without an operation on the curve: as many
/// inputs, outputs and fields as it takes, with keys that differ only at their end.
pub fn full_of_fields() -> Vec<u8> {
    field_limit(false)
}

pub fn full_of_fields_v2() -> Vec<u8> {
    field_limit(true)
}

fn field_limit(v2: bool) -> Vec<u8> {
    let coins: Vec<_> = (0..64).map(|i| (at(false, i), 10_000_000)).collect();
    let outputs: Vec<_> = (0..64).map(|_| (9_900_000, shop())).collect();
    psbt_filled(0, if v2 { 35 } else { 38 }, v2, &coins, &outputs)
}

fn psbt_filled(
    others: usize,
    more: u8,
    v2: bool,
    coins: &[(KeyPath, u64)],
    outputs: &[(u64, To)],
) -> Vec<u8> {
    let more: Vec<u8> = (0..more)
        .flat_map(|i| field(&[&[0x40; 25][..], &[i]].concat(), &[]))
        .collect();
    let master = master();
    let key = |path: KeyPath| -> [u8; 33] {
        let key = master.key(&Secp256k1, path).ok().unwrap();
        key.public_key(&Secp256k1).ok().unwrap()
    };
    let script = |path: KeyPath| {
        let public = key(path);
        if path.taproot {
            let secp = bitcoin::secp256k1::Secp256k1::verification_only();
            let internal = bitcoin::XOnlyPublicKey::from_slice(&public[1..]).unwrap();
            bitcoin::ScriptBuf::new_p2tr(&secp, internal, None).into_bytes()
        } else {
            [&[0, 20][..], &hash160(&public)].concat()
        }
    };
    let claim = |kind: u8, path: KeyPath| {
        let hard = 1u32 << 31;
        let path_numbers = [
            hard + if path.taproot { 86 } else { 84 },
            hard + 1,
            hard + path.account,
        ];
        let numbers = path_numbers
            .into_iter()
            .chain([path.change as u32, path.index]);
        let value: Vec<u8> = master
            .fingerprint()
            .into_iter()
            .chain(numbers.flat_map(u32::to_le_bytes))
            .collect();
        let public = key(path);
        if path.taproot {
            let (origin, internal) = if kind == 6 { (0x16, 0x17) } else { (7, 5) };
            let x = &public[1..];
            let claim = field(&[&[origin][..], x].concat(), &[&[0][..], &value].concat());
            [claim, field(&[internal], x)].concat()
        } else {
            field(&[&[kind][..], &public].concat(), &value)
        }
    };
    let mut inputs = vec![];
    let mut maps = vec![];
    for (i, (path, amount)) in coins.iter().enumerate() {
        let mut paid = vec![(*amount, script(*path))];
        paid.resize(others + 1, (1000, [&[0, 20][..], &[7; 20]].concat()));
        let previous = transaction(&[([i as u8 + 1; 32], 0)], &paid);
        inputs.push((hash256(&previous), 0));
        maps.extend([&field(&[0], &previous)[..], &claim(6, *path), &more].concat());
        if v2 {
            maps.extend(field(&[14], &hash256(&previous)));
            maps.extend(field(&[15], &[0; 4]));
            maps.extend(field(&[16], &0xffff_fffdu32.to_le_bytes()));
        }
        maps.push(0);
    }
    let mut paid = vec![];
    for (amount, to) in outputs {
        match to {
            To::Script(script) => paid.push((*amount, script.clone())),
            To::Own(path) => {
                paid.push((*amount, script(*path)));
                maps.extend(claim(2, *path));
            }
        }
        maps.extend_from_slice(&more);
        if v2 {
            for i in 0..3 {
                maps.extend(field(&[0x41, i], &[]));
            }
            maps.extend(field(&[3], &amount.to_le_bytes()));
            maps.extend(field(&[4], &paid.last().unwrap().1));
        }
        maps.push(0);
    }
    let tx = if v2 {
        [
            field(&[0xfb], &2u32.to_le_bytes()),
            field(&[2], &2u32.to_le_bytes()),
            field(&[4], &[inputs.len() as u8]),
            field(&[5], &[paid.len() as u8]),
        ]
        .concat()
    } else {
        field(&[0], &transaction(&inputs, &paid))
    };
    [b"psbt\xff", &tx[..], &[0], &maps].concat()
}

/// BIP-86 receiving addresses and change, for timing and memory checks.
pub fn tap_payment(n: usize) -> Vec<u8> {
    let path = |change, index| KeyPath {
        taproot: true,
        ..at(change, index)
    };
    let coins: Vec<_> = (0..n as u32)
        .map(|i| (path(false, i), 10_000_000))
        .collect();
    psbt(
        &coins,
        &[
            (7_000_000, taproot(1)),
            (10_000_000 * n as u64 - 7_010_000, To::Own(path(true, 4))),
        ],
    )
}

/// A payment of 0.7 with change.
pub fn payment() -> Vec<u8> {
    let coins = [(at(false, 3), 60_000_000), (at(true, 1), 50_000_000)];
    psbt(
        &coins,
        &[(70_000_000, shop()), (39_990_000, To::Own(at(true, 4)))],
    )
}

/// The pages of a file, straight from the core: the title and all six rows.
pub fn pages(file: &[u8]) -> Vec<(String, [String; 6])> {
    let text = |t: Text| String::from_utf8(t.as_bytes().to_vec()).unwrap();
    let mut keys = vec![WalletKey::EMPTY; 400];
    let master = master();
    let psbt = Psbt::parse(file).ok().unwrap();
    let review = Review::new(&Secp256k1, &master, psbt, &mut keys)
        .ok()
        .unwrap();
    let mut session = Session::new(review).ok().unwrap();
    let mut all = vec![];
    loop {
        let page = session.page().ok().unwrap();
        all.push((text(page.title), page.rows.map(text)));
        if all.len() == session.page_count() {
            return all;
        }
        let Answer::Reading(next) = session.press(Key::Next) else {
            panic!("the session has ended");
        };
        session = next;
    }
}

/// A folder in the place of the card, which goes away at the end.
pub struct Card(pub PathBuf);

impl Card {
    pub fn new(files: &[(&str, &[u8])]) -> Self {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        let count = COUNT.fetch_add(1, Ordering::Relaxed);
        let name = format!("signer-card-{}-{count}", std::process::id());
        let folder = std::env::temp_dir().join(name);
        std::fs::create_dir(&folder).unwrap();
        for (name, bytes) in files {
            std::fs::write(folder.join(name), bytes).unwrap();
        }
        Card(folder)
    }

    pub fn of(scene: &scenes::Scene) -> Self {
        let files = scene.files.iter();
        Self::new(&files.map(|(n, b)| (n.as_str(), &b[..])).collect::<Vec<_>>())
    }

    /// Runs a script with this card. Every frame must be readable.
    pub fn run(&self, script: &str) -> (Simulator, Vec<Seen>) {
        let done = Simulator::script(&self.0, events(script, &self.0).unwrap());
        let seen = done
            .frames
            .iter()
            .map(|f| read(f).expect("not readable"))
            .collect();
        (done, seen)
    }

    pub fn read(&self, name: &str) -> Vec<u8> {
        std::fs::read(self.0.join(name)).unwrap()
    }
}

impl Drop for Card {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

/// All frames of a run must be exactly the ones in the stored picture. With `UPDATE_FRAMES=1` it is
/// written again, for a person to look at.
pub fn same_picture(name: &str, frames: &[Vec<u8>]) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("frames/{name}.png"));
    let new = sheet(frames, 4);
    if std::env::var_os("UPDATE_FRAMES").is_some() {
        std::fs::write(&path, &new).unwrap();
    }
    let decode = |bytes: &[u8]| {
        let mut reader = png::Decoder::new(std::io::Cursor::new(bytes))
            .read_info()
            .unwrap();
        let mut pixels = vec![0; reader.output_buffer_size().unwrap()];
        let info = reader.next_frame(&mut pixels).unwrap();
        (info.width, info.height, pixels)
    };
    let stored = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert!(
        decode(&stored) == decode(&new),
        "{name}: a frame has changed"
    );
}
