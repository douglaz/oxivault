extern crate std;

mod address;
mod codes;
mod digest;
mod hashes;
mod pages;
mod psbt;
mod review;
mod signing;
mod words;

use crate::keys::Wallet;
use crate::review::Decision;
use crate::*;
use std::sync::OnceLock;
use std::vec;
use std::vec::Vec;

fn hex(text: &str) -> Vec<u8> {
    let digits = text.as_bytes().chunks(2);
    digits
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

fn compact(n: usize) -> Vec<u8> {
    match n {
        0..=0xfc => vec![n as u8],
        0xfd..=0xffff => [&[0xfd], &(n as u16).to_le_bytes()[..]].concat(),
        _ => [&[0xfe], &(n as u32).to_le_bytes()[..]].concat(),
    }
}

/// (txid, vout, script)
type In = ([u8; 32], u32, Vec<u8>);
/// (amount, script)
type Out = (u64, Vec<u8>);

fn transaction(inputs: &[In], outputs: &[Out]) -> Vec<u8> {
    let mut bytes = 2u32.to_le_bytes().to_vec();
    bytes.extend(compact(inputs.len()));
    for (txid, vout, script) in inputs {
        bytes.extend(txid);
        bytes.extend(vout.to_le_bytes());
        bytes.extend(compact(script.len()));
        bytes.extend(script);
        bytes.extend(0xffff_fffdu32.to_le_bytes());
    }
    bytes.extend(compact(outputs.len()));
    for (amount, script) in outputs {
        bytes.extend(amount.to_le_bytes());
        bytes.extend(compact(script.len()));
        bytes.extend(script);
    }
    bytes.extend(800_000u32.to_le_bytes());
    bytes
}

/// Fields of a map: (key, value)
type Map = Vec<(Vec<u8>, Vec<u8>)>;

const HARDENED: u32 = 1 << 31;

const FINGERPRINT: [u8; 4] = [0xd3, 0x4d, 0xb3, 0x3f];

/// Bytes in the place of a public key. The core does nothing with a key but hash it.
fn wallet_key(n: u8) -> WalletKey {
    WalletKey {
        path: KeyPath {
            taproot: false,
            account: 0,
            change: n >= 10,
            index: n as u32,
        },
        public_key: [n; 33],
        tap_script: [0; 34],
    }
}

/// The P2WPKH script of the wallet's key `n`.
fn own(n: u8) -> Vec<u8> {
    [&[0, 20][..], &hash160(&[n; 33])].concat()
}

fn shop() -> Vec<u8> {
    [&[0, 20][..], &[0xbb; 20]].concat()
}

/// The value of a claim: the fingerprint and the path of key `n`.
fn derivation(n: u8) -> Vec<u8> {
    let path = [
        0x8000_0054,
        0x8000_0001,
        0x8000_0000,
        (n >= 10) as u32,
        n as u32,
    ];
    let numbers = path.iter().flat_map(|n| n.to_le_bytes());
    FINGERPRINT.into_iter().chain(numbers).collect()
}

/// A field that claims something for key `n`. `kind` is 6 for inputs and 2 for outputs.
fn claim(kind: u8, n: u8) -> (Vec<u8>, Vec<u8>) {
    ([&[kind][..], &[n; 33]].concat(), derivation(n))
}

/// No curve at all. It gives this signature, and accepts it or not.
#[derive(Clone, Copy, Default)]
struct Pretends {
    signature: Option<[u8; 64]>,
    accepts: bool,
}

impl Curve for Pretends {
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]> {
        Some(core::array::from_fn(|i| secret[i % 32]))
    }
    fn tweak_public(&self, _: &[u8; 33], _: &[u8; 32]) -> Option<[u8; 33]> {
        None
    }
    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]> {
        Some(*secret)
    }
    fn add(&self, _: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        Some(*tweak)
    }
    fn sign(&self, _: &[u8; 32], _: &[u8; 32]) -> Option<[u8; 64]> {
        self.signature
    }
    fn verify(&self, _: &[u8; 33], _: &[u8; 32], signature: &[u8; 64]) -> bool {
        assert_eq!(Some(*signature), self.signature);
        self.accepts
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        self.sign(secret, digest)
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        let _ = (key, digest);
        assert_eq!(Some(*signature), self.signature);
        self.accepts
    }
}

/// A file and the wallet's keys. At first, two coins of 60,000 and 50,000 satoshis at the keys 1 and
/// 2 pay 70,000 to a shop and 39,000 back to key 14, which is on the change branch.
struct Case {
    inputs: Vec<In>,
    outputs: Vec<Out>,
    global: Map,
    /// The maps of the inputs, then the maps of the outputs.
    maps: Vec<Map>,
    keys: Vec<WalletKey>,
}

fn first() -> Vec<u8> {
    let input = ([9; 32], 7, vec![1, 2, 3]);
    transaction(&[input], &[(5, shop()), (60_000, own(1))])
}

fn second() -> Vec<u8> {
    transaction(&[([8; 32], 0, vec![])], &[(50_000, own(2))])
}

impl Case {
    fn new() -> Self {
        Case {
            inputs: vec![
                (hash256(&first()), 1, vec![]),
                (hash256(&second()), 0, vec![]),
            ],
            outputs: vec![(70_000, shop()), (39_000, own(14))],
            // A field that nobody knows.
            global: vec![(vec![0x77, 1], vec![3])],
            maps: vec![
                vec![(vec![0], first()), claim(6, 1)],
                vec![(vec![0], second()), claim(6, 2)],
                vec![],
                vec![claim(2, 14)],
            ],
            keys: [1, 2, 5, 14].map(wallet_key).to_vec(),
        }
    }

    fn file(&self) -> Vec<u8> {
        let tx = transaction(&self.inputs, &self.outputs);
        let mut file = b"psbt\xff".to_vec();
        let global = [vec![(vec![0], tx)], self.global.clone()].concat();
        for map in core::iter::once(&global).chain(&self.maps) {
            for (key, value) in map {
                file.extend(compact(key.len()));
                file.extend(key);
                file.extend(compact(value.len()));
                file.extend(value);
            }
            file.push(0);
        }
        file
    }

    fn wallet(&self) -> Wallet<'_> {
        static MASTER: OnceLock<Master> = OnceLock::new();
        let words = b"legal winner thank year wave sausage worth useful legal winner thank yellow";
        Wallet {
            // A review does not ask for the master key. It is not the one of `FINGERPRINT`.
            master: MASTER.get_or_init(|| {
                Master::from_words(&Pretends::default(), words, b"")
                    .ok()
                    .unwrap()
            }),
            fingerprint: FINGERPRINT,
            keys: &self.keys,
        }
    }

    fn check<R>(&self, look: impl FnOnce(Result<Review<'_>, Refusal>) -> R) -> R {
        let file = self.file();
        look(Psbt::parse(&file).and_then(|psbt| Review::check(psbt, self.wallet())))
    }
}

/// What the usual case gives after one change.
fn refusal(change: impl FnOnce(&mut Case)) -> Option<Refusal> {
    let mut case = Case::new();
    change(&mut case);
    case.check(|review| review.err())
}
