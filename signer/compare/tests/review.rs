//! Reviews, digests, refusals and signed files against the `bitcoin` crate, on random files.
//!
//! `expected_review` says what the core must answer, with the `bitcoin` crate as the reader. The
//! rules about claims are written out there a second time.

use bitcoin::bip32::{ChildNumber, DerivationPath, Xpriv};
use bitcoin::consensus::{deserialize, serialize};
use bitcoin::hashes::Hash;
use bitcoin::hex::DisplayHex;
use bitcoin::secp256k1::{Message, Secp256k1, SecretKey};
use bitcoin::sighash::{EcdsaSighashType, SighashCache};
use bitcoin::transaction::Version;
use bitcoin::{
    absolute, Address, Amount, Network, OutPoint, Psbt, PublicKey, ScriptBuf, Transaction, TxIn,
    TxOut, Txid, WPubkeyHash, Witness,
};
use oxivault_signer_core as core;
use oxivault_signer_curve as curve;
use std::cell::RefCell;
use std::collections::HashMap;

mod common;
use common::*;

const PREVIOUS: u8 = 0x00;
const WITNESS_UTXO: u8 = 0x01;
const SIGHASH_TYPE: u8 = 0x03;
const INPUT_KEY: u8 = 0x06;
const OUTPUT_KEY: u8 = 0x02;
const SIGNATURE: u8 = 0x02;
const HARDENED: u32 = 1 << 31;

struct Case {
    maps: Vec<Map>,
    /// Some keys of the wallet, which the file is about.
    keys: Vec<core::WalletKey>,
}

// ---- The wallet ----

/// A library that remembers its answers, because all files here are about the same few keys.
#[derive(Default)]
struct Remembers {
    public_keys: RefCell<HashMap<[u8; 32], Option<[u8; 33]>>>,
}

impl core::Curve for Remembers {
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]> {
        let mut known = self.public_keys.borrow_mut();
        *known
            .entry(*secret)
            .or_insert_with(|| curve::Secp256k1.public_key(secret))
    }
    fn tweak_public(&self, key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]> {
        curve::Secp256k1.tweak_public(key, tweak)
    }
    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]> {
        curve::Secp256k1.negate(secret)
    }
    fn add(&self, secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        curve::Secp256k1.add(secret, tweak)
    }
    fn sign(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        curve::Secp256k1.sign(secret, digest)
    }
    fn verify(&self, public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        curve::Secp256k1.verify(public_key, digest, signature)
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        curve::Secp256k1.sign_schnorr(secret, digest)
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        curve::Secp256k1.verify_schnorr(key, digest, signature)
    }
}

/// The same words for the core and for the `bitcoin` crate, which says what the keys must be.
struct OurWallet {
    curve: Remembers,
    core: core::Master,
    root: Xpriv,
    fingerprint: [u8; 4],
    public_keys: RefCell<HashMap<(u32, bool, u32), [u8; 33]>>,
}

const WORDS: &str = "legal winner thank year wave sausage worth useful legal winner thank yellow";

impl OurWallet {
    fn new() -> Self {
        let curve = Remembers::default();
        let core = accepted(core::Master::from_words(&curve, WORDS.as_bytes(), b""));
        let seed = bip39::Mnemonic::parse(WORDS).unwrap().to_seed("");
        let root = Xpriv::new_master(Network::Testnet, &seed).unwrap();
        OurWallet {
            curve,
            core,
            root,
            fingerprint: root.fingerprint(&Secp256k1::new()).to_bytes(),
            public_keys: RefCell::default(),
        }
    }

    fn secret_key(&self, path: core::KeyPath) -> SecretKey {
        let steps: DerivationPath = vec![
            ChildNumber::from_hardened_idx(84).unwrap(),
            ChildNumber::from_hardened_idx(1).unwrap(),
            ChildNumber::from_hardened_idx(path.account).unwrap(),
            ChildNumber::from_normal_idx(path.change as u32).unwrap(),
            ChildNumber::from_normal_idx(path.index).unwrap(),
        ]
        .into();
        let key = self.root.derive_priv(&Secp256k1::new(), &steps);
        key.unwrap().private_key
    }

    fn key(&self, path: core::KeyPath) -> core::WalletKey {
        let mut known = self.public_keys.borrow_mut();
        let public_key = *known
            .entry((path.account, path.change, path.index))
            .or_insert_with(|| {
                self.secret_key(path)
                    .public_key(&Secp256k1::new())
                    .serialize()
            });
        core::WalletKey {
            path,
            public_key,
            tap_script: [0; 34],
        }
    }

    /// The field that says that something belongs to this key.
    fn claim(&self, kind: u8, key: &core::WalletKey) -> (Vec<u8>, Vec<u8>) {
        let path = &key.path;
        let numbers = [
            HARDENED + 84,
            HARDENED + 1,
            HARDENED + path.account,
            path.change as u32,
            path.index,
        ];
        let numbers = numbers.iter().flat_map(|n| n.to_le_bytes());
        let value = self.fingerprint.into_iter().chain(numbers).collect();
        ([&[kind][..], &key.public_key].concat(), value)
    }

    /// The core's review, with memory that already holds whatever the file claims.
    fn review<'a>(
        &'a self,
        file: &'a [u8],
        space: &'a mut Vec<core::WalletKey>,
    ) -> Result<core::Review<'a>, core::Refusal> {
        for map in split(file).unwrap_or_default() {
            for (name, value) in map {
                if let (Ok(public_key), Some(path)) = (name[1..].try_into(), path(&value)) {
                    space.push(core::WalletKey {
                        path,
                        public_key,
                        tap_script: [0; 34],
                    });
                }
            }
        }
        space.resize(128, core::WalletKey::EMPTY);
        let psbt = core::Psbt::parse(file)?;
        core::Review::new(&self.curve, &self.core, psbt, space)
    }
}

/// The path in the value of a claim, if it is one of BIP-84 on the test networks.
fn path(value: &[u8]) -> Option<core::KeyPath> {
    let (numbers, []) = value.get(4..)?.as_chunks() else {
        return None;
    };
    let numbers: Vec<_> = numbers.iter().map(|n| u32::from_le_bytes(*n)).collect();
    let [purpose, coin, account, branch, index] = numbers[..] else {
        return None;
    };
    let good = purpose == HARDENED + 84
        && coin == HARDENED + 1
        && account >= HARDENED
        && branch < 2
        && index < HARDENED;
    good.then(|| core::KeyPath {
        taproot: false,
        account: account - HARDENED,
        change: branch == 1,
        index,
    })
}

// ---- What the core must answer ----

fn own_script(public_key: &[u8]) -> ScriptBuf {
    ScriptBuf::new_p2wpkh(&WPubkeyHash::hash(public_key))
}

/// The value of a type without key data. The outer `None` means that there is key data.
fn plain(map: &Map, kind: u8) -> Option<Option<&Vec<u8>>> {
    let mut found = map.iter().filter(|(key, _)| key[0] == kind);
    match found.next() {
        None => Some(None),
        Some((key, value)) => (key.len() == 1 && found.next().is_none()).then_some(Some(value)),
    }
}

/// The wallet's key that owns the script. The outer `None` means that the file must be refused.
fn owner(
    wallet: &OurWallet,
    map: &Map,
    kind: u8,
    script: &ScriptBuf,
) -> Option<Option<core::WalletKey>> {
    // The random extra field can also be a BIP-371 field. This suite generates
    // BIP-84 wallet claims, so any internal key on one of them is inconsistent.
    let input = kind == INPUT_KEY;
    let (tap, internal) = if input { (0x16, 0x17) } else { (7, 5) };
    for (key, value) in map {
        if matches!((input, key[0]), (true, 0x14 | 0x15 | 0x18) | (false, 6))
            || (key[0] == tap
                && (value.first() != Some(&0) || value[1..].starts_with(&wallet.fingerprint)))
        {
            return None;
        }
    }
    let mine = |(key, value): &&(Vec<u8>, Vec<u8>)| {
        key[0] == kind && value.starts_with(&wallet.fingerprint)
    };
    let claims: Vec<_> = map.iter().filter(mine).collect();
    let (claimed, value) = match claims[..] {
        [] => return Some(None),
        [one] => one,
        _ => return None,
    };
    if plain(map, internal)?.is_some() {
        return None;
    }
    let key = wallet.key(path(value)?);
    let good = claimed[1..] == key.public_key && *script == own_script(&key.public_key);
    good.then_some(Some(key))
}

struct Expected {
    tx: Transaction,
    spent: Vec<(TxOut, core::WalletKey)>,
    /// What the user must see of each output.
    shown: Vec<String>,
}

fn expected_review(file: &[u8], wallet: &OurWallet) -> Option<Expected> {
    let tx = expected(file)?;
    if tx.is_lock_time_enabled() && tx.lock_time.is_block_time()
        || tx
            .input
            .iter()
            .any(|i| i.sequence.is_time_locked() && i.sequence.0 & 0xffff != 0)
    {
        return None;
    }
    let maps = split(file)?;
    let (inputs, outputs) = maps[1..].split_at(tx.input.len());
    let mut spent = Vec::new();
    for (i, (input, map)) in tx.input.iter().zip(inputs).enumerate() {
        let point = input.previous_output;
        if tx.input[..i].iter().any(|o| o.previous_output == point) {
            return None;
        }
        let previous: Transaction = deserialize(plain(map, PREVIOUS)??).ok()?;
        if previous.input.is_empty() || previous.compute_txid() != point.txid {
            return None;
        }
        let output = previous.output.get(point.vout as usize)?.clone();
        if plain(map, WITNESS_UTXO)?.is_some_and(|value| *value != serialize(&output))
            || plain(map, SIGHASH_TYPE)?.is_some_and(|value| value[..] != [1, 0, 0, 0])
        {
            return None;
        }
        let key = owner(wallet, map, INPUT_KEY, &output.script_pubkey)??;
        spent.push((output, key));
    }
    let mut shown = Vec::new();
    for (output, map) in tx.output.iter().zip(outputs) {
        let script = &output.script_pubkey;
        let address = || {
            Some(
                Address::from_script(script, Network::Testnet)
                    .ok()?
                    .to_string(),
            )
        };
        let used = || spent.iter().map(|(_, key)| key.path);
        let near = |path: core::KeyPath| {
            path.change
                && used().all(|p| p.account == path.account)
                && path.index < 100_000
                && used().any(|p| path.index <= p.index + 100)
        };
        shown.push(match owner(wallet, map, OUTPUT_KEY, script)? {
            Some(key) if near(key.path) => format!("change {}", place(key.path)),
            Some(key) => format!("own {} {}", place(key.path), address()?),
            None if script.is_op_return() => format!("data {:?}", &script.as_bytes()[1..]),
            None => address()?,
        });
    }
    let total_in: u128 = spent.iter().map(|(o, _)| o.value.to_sat() as u128).sum();
    let total_out: u128 = tx.output.iter().map(|o| o.value.to_sat() as u128).sum();
    let good = !tx.output.is_empty() && total_in <= MAX_MONEY && total_out <= total_in;
    good.then_some(Expected { tx, spent, shown })
}

// ---- Comparing ----

fn place(path: core::KeyPath) -> String {
    format!("{}/{}/{}", path.account, path.change as u32, path.index)
}

fn text(address: core::Text) -> String {
    String::from_utf8(address.as_bytes().to_vec()).unwrap()
}

fn bitcoins(satoshis: u64) -> String {
    let amount = Amount::from_sat(satoshis);
    format!(
        "{:.8} BTC",
        amount.display_in(bitcoin::Denomination::Bitcoin)
    )
}

fn cut(text: &str, size: usize) -> Vec<String> {
    let rows = text.as_bytes().chunks(size);
    rows.map(|row| String::from_utf8(row.to_vec()).unwrap())
        .collect()
}

/// Rows of `size` characters, in groups of four.
fn groups(text: &str, size: usize) -> Vec<String> {
    let rows = cut(text, size).into_iter();
    rows.map(|row| cut(&row, 4).join(" ")).collect()
}

/// A title and the rows below it.
type Page = (String, Vec<String>);

fn add_pages(pages: &mut Vec<Page>, title: &str, rows: &[String]) {
    pages.extend(rows.chunks(6).map(|rows| (title.into(), rows.to_vec())));
}

/// Goes through the session to its end. It must show exactly these pages, and only then sign.
fn read_through<'a>(review: core::Review<'a>, pages: &[Page]) -> core::SigningRequest<'a> {
    let mut session = accepted(core::Session::new(review));
    assert_eq!(session.page_count(), pages.len());
    for (i, (title, rows)) in pages.iter().enumerate() {
        assert_eq!(session.position(), i);
        let page = accepted(session.page());
        assert_eq!(text(page.title), *title);
        let mut seen = page.rows.map(text).to_vec();
        seen.retain(|row| !row.is_empty());
        assert_eq!(seen, *rows);
        let key = if i + 1 == pages.len() {
            core::Key::Approve
        } else {
            core::Key::Next
        };
        session = match session.press(key) {
            core::Answer::Reading(session) => session,
            core::Answer::Approved(request) if i + 1 == pages.len() => return request,
            _ => panic!("the session ended early"),
        };
    }
    panic!("the last page did not approve")
}

/// Signs too, if `signs`.
fn same_review(
    file: &[u8],
    review: core::Review,
    expected: Expected,
    wallet: &OurWallet,
    signs: bool,
) -> &'static str {
    let Expected { tx, spent, shown } = expected;
    let sum =
        |list: &mut dyn Iterator<Item = &TxOut>| -> u64 { list.map(|o| o.value.to_sat()).sum() };
    let total_in = sum(&mut spent.iter().map(|(o, _)| o));
    let paired = || tx.output.iter().zip(&shown);
    let to = |kind| {
        sum(&mut paired()
            .filter(|(_, s)| s.starts_with(kind))
            .map(|(o, _)| o))
    };
    let (change, own) = (to("change"), to("own"));
    let (all, others) = (review.fee() + change + own, review.total_to_others());
    assert_eq!(review.fee(), total_in - sum(&mut tx.output.iter()));
    assert_eq!(review.total_to_ourselves(), own);
    assert_eq!(others, total_in - all);
    assert_eq!(review.output_count(), shown.len());
    let mut pages = vec![];
    for (i, (output, expected)) in paired().enumerate() {
        let ours = review.output(i).ok().unwrap();
        assert_eq!(ours.amount, output.value.to_sat());
        let destination = match ours.destination {
            core::Destination::Change(path) => format!("change {}", place(path)),
            core::Destination::OwnAddress(path, a) => format!("own {} {}", place(path), text(a)),
            core::Destination::Address(a) => text(a),
            core::Destination::Data(data) => format!("data {data:?}"),
        };
        assert_eq!(destination, *expected);
        // The same on the pages.
        let at = |path: core::KeyPath| {
            let branch = path.change as u32;
            format!("m/84h/1h/{}h/{branch}/{}", path.account, path.index)
        };
        let (word, rows) = match ours.destination {
            core::Destination::Change(path) => (
                "change",
                [&["comes back to you at".into()][..], &cut(&at(path), 20)].concat(),
            ),
            core::Destination::OwnAddress(path, a) => (
                "yourself",
                [groups(&text(a), 16), cut(&at(path), 20)].concat(),
            ),
            core::Destination::Address(a) => ("payment", groups(&text(a), 16)),
            core::Destination::Data(data) => (
                "data",
                [
                    &["is lost, with data".into()][..],
                    &groups(&data.to_lower_hex_string(), 16),
                ]
                .concat(),
            ),
        };
        let title = format!("Output {} of {}: {word}", i + 1, shown.len());
        add_pages(
            &mut pages,
            &title,
            &[&[bitcoins(ours.amount)], &rows[..]].concat(),
        );
    }
    let fee = review.fee();
    add_pages(
        &mut pages,
        "Totals",
        &[
            "To others".into(),
            bitcoins(others),
            "To you besides change".into(),
            bitcoins(own),
            "Fee".into(),
            bitcoins(fee),
        ],
    );
    let no_payment = shown.iter().all(|s| s.contains(' '));
    let paid = if no_payment { own } else { others - to("data") };
    if u128::from(fee) * 100 > u128::from(paid) * 5 {
        let paid = bitcoins(paid);
        let rows = [
            "The fee is above 5 %".into(),
            "of what is paid.".into(),
            "Fee".into(),
            bitcoins(fee),
            "Paid".into(),
            paid,
        ];
        add_pages(&mut pages, "Warning: high fee", &rows);
    }
    if shown.iter().any(|s| s.starts_with("own")) {
        let rows = [
            "An output pays one of",
            "your own addresses,",
            "but it is not where",
            "change should go.",
        ];
        add_pages(&mut pages, "Warning: not change", &rows.map(String::from));
    }
    if no_payment {
        let rows = ["No output pays", "anybody else."];
        add_pages(&mut pages, "Warning: no payment", &rows.map(String::from));
    }
    if tx.is_lock_time_enabled() && tx.lock_time != absolute::LockTime::ZERO {
        let height = tx.lock_time.to_consensus_u32().to_string();
        let rows = [
            "The network accepts",
            "this payment only",
            "after block",
            &height,
            "If it has not arrived",
            "do not pay again.",
        ];
        add_pages(&mut pages, "Block height", &rows.map(String::from));
    }
    let delay = tx
        .input
        .iter()
        .filter(|i| i.sequence.is_height_locked())
        .map(|i| i.sequence.0 as u16)
        .max()
        .unwrap_or(0);
    if delay != 0 {
        let rows = [
            "This payment may wait",
            "until one coin has",
            &delay.to_string(),
            "confirmations.",
            "If it has not arrived",
            "do not pay again.",
        ];
        add_pages(&mut pages, "Age of the coins", &rows.map(String::from));
    }
    let rows = ["You have now seen all", "there is to see."];
    add_pages(
        &mut pages,
        "Sign this transaction?",
        &rows.map(String::from),
    );
    let request = read_through(review, &pages);
    assert_eq!(request.input_count(), spent.len());
    let mut cache = SighashCache::new(&tx);
    for (i, (output, key)) in spent.iter().enumerate() {
        let ours = request.to_sign(i).ok().unwrap();
        let all = EcdsaSighashType::All;
        let digest = cache.p2wpkh_signature_hash(i, &output.script_pubkey, output.value, all);
        assert_eq!(ours.digest, digest.unwrap().to_byte_array());
        assert_eq!(ours.key.public_key, key.public_key);
    }
    if signs {
        same_signed_file(file, &request, wallet)
    } else {
        "accepted"
    }
}

/// The crate signs the digests with the wallet's keys, and puts the signatures in the file.
fn same_signed_file(
    file: &[u8],
    request: &core::SigningRequest,
    wallet: &OurWallet,
) -> &'static str {
    let secp = Secp256k1::new();
    let mut maps = split(file).unwrap();
    let mut fresh = true;
    for i in 0..request.input_count() {
        let core::ToSign { key, digest } = accepted(request.to_sign(i));
        let digest = Message::from_digest(digest);
        let der = secp.sign_ecdsa(&digest, &wallet.secret_key(key.path));
        // The name of the field has the public key, and the value ends with the type ALL.
        let name = [&[SIGNATURE][..], &key.public_key].concat();
        fresh &= maps[1 + i].iter().all(|(other, _)| *other != name);
        maps[1 + i].push((name, [&der.serialize_der()[..], &[1]].concat()));
    }
    let expected = join(&maps);
    let mut out = vec![0xee; expected.len() + 3];
    let mut space = vec![core::Signature::EMPTY; request.input_count()];
    match request.sign(&wallet.curve, &mut space, &mut out) {
        Ok(length) => {
            assert!(fresh && out[..length] == expected && out[length..] == [0xee; 3]);
            let small = request.sign(&wallet.curve, &mut space, &mut out[..length - 1]);
            assert_eq!(small.err().map(name).as_deref(), Some("OutputTooSmall"));
            "accepted and signed"
        }
        Err(refusal) => {
            assert!(!fresh && name(refusal) == "AlreadySigned");
            "accepted, but signed already"
        }
    }
}

fn compare(case: &Case, wallet: &OurWallet, tally: &mut Tally, signs: bool) {
    let file = join(&case.maps);
    let mut space = vec![];
    let ours = wallet.review(&file, &mut space);
    let answer = match (ours, expected_review(&file, wallet)) {
        (Ok(review), Some(expected)) => same_review(&file, review, expected, wallet, signs).into(),
        (Err(refusal), None) => name(refusal),
        (ours, _) => panic!("only one accepts ({:?}): {file:02x?}", ours.err().map(name)),
    };
    *tally.entry(answer).or_default() += 1;
}

// ---- Official transactions ----

/// Each official transaction, with its witness data and without, as the previous transaction of one
/// that spends its first output. Its scripts are not the wallet's, so the answer is `InputNotOurs`,
/// which comes after the check of the ID.
#[test]
fn official_previous_transactions() {
    let mut tally = Tally::new();
    let wallet = OurWallet::new();
    for bytes in official() {
        let Ok(previous) = deserialize::<Transaction>(&bytes) else {
            continue;
        };
        let mut plain = previous.clone();
        for input in &mut plain.input {
            input.witness = Witness::new();
        }
        let txid = previous.compute_txid();
        let tx = Transaction {
            version: Version::TWO,
            lock_time: absolute::LockTime::ZERO,
            input: vec![TxIn {
                previous_output: OutPoint { txid, vout: 0 },
                ..TxIn::default()
            }],
            output: vec![],
        };
        for previous in [previous, plain] {
            let global = vec![(vec![UNSIGNED_TX], serialize(&tx))];
            let input = vec![(vec![PREVIOUS], serialize(&previous))];
            let case = Case {
                maps: vec![global, input],
                keys: vec![],
            };
            let mut with_output = tx.clone();
            with_output.output = vec![TxOut {
                value: Amount::ZERO,
                script_pubkey: own_script(&[]),
            }];
            let mut case = case;
            case.maps[0][0].1 = serialize(&with_output);
            case.maps.push(vec![]);
            compare(&case, &wallet, &mut tally, false);
        }
    }
    println!("official previous transactions: {tally:?}");
    assert!(tally["InputNotOurs"] > 300, "{tally:?}");
}

// ---- Random files ----

impl Random {
    fn path(&mut self) -> core::KeyPath {
        core::KeyPath {
            taproot: false,
            account: self.one_in(12) as u32,
            change: self.one_in(2),
            index: match self.below(8) {
                0 => (HARDENED - 1) >> self.below(25),
                1 => 200 + self.below(3) as u32,
                _ => 98 + self.below(5) as u32,
            },
        }
    }

    /// A script of somebody else: one with an address, data, or anything.
    fn foreign_script(&mut self) -> ScriptBuf {
        let mut bytes = |n: usize| -> Vec<u8> { (0..n).map(|_| self.next() as u8).collect() };
        let (a, b) = (bytes(20), bytes(32));
        ScriptBuf::from_bytes(match self.below(24) {
            0..=4 => [&[0x76, 0xa9, 20][..], &a, &[0x88, 0xac]].concat(),
            5..=8 => [&[0xa9, 20][..], &a, &[0x87]].concat(),
            9..=14 => [&[0x51, 32][..], &b].concat(),
            15..=19 => [&[0, 20][..], &a].concat(),
            20..=22 => [&[0x6a, 20][..], &a].concat(),
            _ if self.one_in(10) => b,
            _ => [&[0, 32][..], &b].concat(),
        })
    }

    /// An extra field, sometimes a BIP-371 field.
    fn unknown(&mut self) -> (Vec<u8>, Vec<u8>) {
        let key = [
            &[0x10 + self.below(100) as u8][..],
            &self.next().to_le_bytes(),
        ]
        .concat();
        (key, vec![self.next() as u8; self.below(5)])
    }

    /// Keep enough signable cases for the digest and signed-file comparisons.
    fn payment(&mut self, inputs: Vec<TxIn>, outputs: Vec<TxOut>) -> Transaction {
        let mut tx = self.transaction(inputs, outputs);
        tx.lock_time =
            absolute::LockTime::from_consensus(tx.lock_time.to_consensus_u32() % 500_000_000);
        for input in &mut tx.input {
            // Delays in blocks and none, with the borders of both. Those in time come from `spoil`.
            input.sequence.0 = match self.below(8) {
                0 => 1,
                1 => 0xffff,
                2 => 0x0040_0000,
                3 => 0x8040_0001,
                _ => input.sequence.0 & !(1 << 22),
            };
        }
        tx
    }

    /// A file that spends the wallet's coins, half of them from transactions with witness data.
    fn case(&mut self, wallet: &OurWallet) -> Case {
        let keys: Vec<_> = (0..6).map(|_| wallet.key(self.path())).collect();
        let (mut inputs, mut maps) = (vec![], vec![]);
        let mut budget = 0u64;
        for _ in 0..self.count().max(1) {
            let key = &keys[self.below(6)];
            let mut outputs: Vec<_> = (0..1 + self.below(3)).map(|_| self.output()).collect();
            let vout = self.below(outputs.len());
            outputs[vout].script_pubkey = own_script(&key.public_key);
            let output = outputs[vout].clone();
            let point = OutPoint {
                txid: Txid::from_byte_array([self.next() as u8; 32]),
                vout: self.next() as u32,
            };
            let mut older = self.input(point);
            older.script_sig = self.script();
            if self.one_in(2) {
                let items: Vec<_> = (0..self.below(3)).map(|_| self.script()).collect();
                older.witness = Witness::from_slice(&items);
            }
            let older = self.transaction(vec![older], outputs);
            budget = budget.saturating_add(output.value.to_sat());
            let point = OutPoint {
                txid: older.compute_txid(),
                vout: vout as u32,
            };
            inputs.push(self.input(point));
            let mut map = vec![
                (vec![PREVIOUS], serialize(&older)),
                wallet.claim(INPUT_KEY, key),
            ];
            if self.one_in(3) {
                map.push((vec![WITNESS_UTXO], serialize(&output)));
            }
            if self.one_in(3) {
                map.push((vec![SIGHASH_TYPE], vec![1, 0, 0, 0]));
            }
            if self.one_in(8) {
                let key = &keys[self.below(6)].public_key;
                let name = [&[SIGNATURE][..], key].concat();
                map.push((name, vec![0x30; 8 + self.below(65)]));
            }
            maps.push(map);
        }
        let mut outputs = vec![];
        for _ in 0..self.count().max(1) {
            let (script_pubkey, map) = if self.one_in(3) {
                let key = &keys[self.below(6)];
                let map = if self.one_in(8) {
                    vec![]
                } else {
                    vec![wallet.claim(OUTPUT_KEY, key)]
                };
                (own_script(&key.public_key), map)
            } else {
                (self.foreign_script(), vec![])
            };
            let most = if self.one_in(6) { budget } else { budget / 2 };
            let value = match self.below(400) {
                0 => self.amount().to_sat(),
                _ => (self.next() % 1_000_000).min(most),
            };
            budget = budget.saturating_sub(value);
            let value = Amount::from_sat(value);
            outputs.push(TxOut {
                value,
                script_pubkey,
            });
            maps.push(map);
        }
        for map in &mut maps {
            if self.one_in(4) {
                let at = self.below(map.len() + 1);
                map.insert(at, self.unknown());
            }
        }
        let tx = serialize(&self.payment(inputs, outputs));
        maps.insert(0, vec![(vec![UNSIGNED_TX], tx)]);
        Case { maps, keys }
    }

    /// Changes one thing about a case. Most of these are attacks.
    fn spoil(&mut self, wallet: &OurWallet, case: &mut Case) {
        let mut tx: Transaction = deserialize(&case.maps[0][0].1).unwrap();
        let inputs = tx.input.len();
        let i = self.below(inputs);
        let o = self.below(tx.output.len());
        let key = case.keys[self.below(6)];
        let (input, output) = (1 + i, 1 + inputs + o);
        match self.below(18) {
            // The amount or the script of a coin, stated wrongly, or its previous transaction.
            0 => {
                let value = case.maps[input][0].1.clone();
                let Ok(older) = deserialize::<Transaction>(&value) else {
                    return;
                };
                let mut stated = older.output[tx.input[i].previous_output.vout as usize].clone();
                stated.value = Amount::from_sat(stated.value.to_sat() / 2);
                case.maps[input].retain(|(k, _)| k[0] != WITNESS_UTXO);
                case.maps[input].push((vec![WITNESS_UTXO], serialize(&stated)));
            }
            1 => case.maps[input].retain(|(k, _)| k[0] != PREVIOUS),
            2 => {
                let at = case.maps[input].iter().position(|(k, _)| k[0] == PREVIOUS);
                self.damage(&mut case.maps[input][at.unwrap()].1);
            }
            3 => tx.input[i].previous_output.vout += self.below(3) as u32,
            // An unusual type of signature.
            4 => {
                case.maps[input].retain(|(k, _)| k[0] != SIGHASH_TYPE);
                let kind = [0, 2, 3, 0x81][self.below(4)];
                case.maps[input].push((vec![SIGHASH_TYPE], vec![kind, 0, 0, 0]));
            }
            // The same coin twice.
            5 => {
                tx.input.push(tx.input[i].clone());
                case.maps.insert(1 + inputs, case.maps[input].clone());
            }
            6 => case.maps[input].retain(|(k, _)| k[0] != INPUT_KEY),
            // Change that is not ours, or not only ours.
            7 => case.maps[output].push(wallet.claim(OUTPUT_KEY, &key)),
            8 => tx.output[o].script_pubkey = own_script(&self.next().to_le_bytes()),
            // A path that is not ours.
            9 | 10 => {
                if let Some((_, value)) = case.maps[output].iter_mut().find(|(k, _)| k.len() == 34)
                {
                    let at = self.below(value.len());
                    value[at] ^= 1 << self.below(8);
                }
            }
            11 => {
                let claimed = &mut case.maps[input].iter_mut().find(|(k, _)| k.len() == 34);
                claimed.as_mut().unwrap().0[1 + self.below(33)] ^= 1;
            }
            // A key that is ours, but at another path.
            12 => {
                let other = core::WalletKey {
                    path: self.path(),
                    ..key
                };
                case.maps[output] = vec![wallet.claim(OUTPUT_KEY, &other)];
                tx.output[o].script_pubkey = own_script(&key.public_key);
            }
            13 => tx.output.clear(),
            14 => {
                let repeated = case.maps[input][0].clone();
                case.maps[input].push(repeated);
            }
            15 => tx.input[i].sequence.0 = 0x0040_0000 | [1, 0xffff][self.below(2)],
            16 => tx.lock_time = absolute::LockTime::from_consensus(500_000_000),
            _ => {
                let map = self.below(case.maps.len());
                if let Some((key, _)) = case.maps[map].last_mut() {
                    self.damage(key);
                }
                case.maps[map].retain(|(key, _)| !key.is_empty());
                return;
            }
        }
        if tx.output.is_empty() {
            case.maps.truncate(1 + inputs);
        }
        let at = case.maps[0].iter().position(|(k, _)| k[0] == UNSIGNED_TX);
        case.maps[0][at.unwrap()].1 = serialize(&tx);
    }
}

// ---- Real signatures ----

/// The crate reads the signed file, and finds the signatures valid for its own digests.
#[test]
fn the_crate_accepts_the_signatures() {
    let secp = Secp256k1::new();
    let wallet = OurWallet::new();
    let paths = [0, 1].map(|index| core::KeyPath {
        taproot: false,
        account: 0,
        change: false,
        index,
    });
    let keys = paths.map(|path| wallet.key(path));
    let mut random = Random(5);
    let (mut inputs, mut maps) = (vec![], vec![vec![]]);
    for key in &keys {
        let coin = TxOut {
            value: Amount::from_sat(50_000),
            script_pubkey: own_script(&key.public_key),
        };
        let older = random.input(OutPoint {
            txid: Txid::from_byte_array([7; 32]),
            vout: key.path.index,
        });
        let older = random.transaction(vec![older], vec![coin]);
        inputs.push(random.input(OutPoint {
            txid: older.compute_txid(),
            vout: 0,
        }));
        maps.push(vec![
            (vec![PREVIOUS], serialize(&older)),
            wallet.claim(INPUT_KEY, key),
        ]);
    }
    let payment = TxOut {
        value: Amount::from_sat(99_000),
        script_pubkey: own_script(&[3; 33]),
    };
    let tx = random.payment(inputs, vec![payment]);
    maps[0].push((vec![UNSIGNED_TX], serialize(&tx)));
    maps.push(vec![]);
    let file = join(&maps);

    let mut space = vec![];
    let review = accepted(wallet.review(&file, &mut space));
    let request = approve(review);
    let mut out = vec![0; 2 * file.len()];
    let mut space = [core::Signature::EMPTY; 2];
    let length = accepted(request.sign(&wallet.curve, &mut space, &mut out));

    let before = Psbt::deserialize(&file).unwrap();
    let mut after = Psbt::deserialize(&out[..length]).unwrap();
    let mut cache = SighashCache::new(&before.unsigned_tx);
    for (i, key) in keys.iter().enumerate() {
        let key = PublicKey::from_slice(&key.public_key).unwrap();
        let sigs = std::mem::take(&mut after.inputs[i].partial_sigs);
        assert_eq!(sigs.len(), 1);
        let coin = own_script(&key.to_bytes());
        let (value, all) = (Amount::from_sat(50_000), EcdsaSighashType::All);
        let digest = cache.p2wpkh_signature_hash(i, &coin, value, all).unwrap();
        assert_eq!(sigs[&key].sighash_type, all);
        let message = Message::from_digest(digest.to_byte_array());
        secp.verify_ecdsa(&message, &sigs[&key].signature, &key.inner)
            .unwrap();
    }
    // Without the signatures it is the same file again.
    assert_eq!(after, before);
}

/// Reads every page and approves.
fn approve(review: core::Review<'_>) -> core::SigningRequest<'_> {
    let mut session = accepted(core::Session::new(review));
    for _ in 1..session.page_count() {
        let core::Answer::Reading(next) = session.press(core::Key::Next) else {
            panic!("the review ends early");
        };
        session = next;
    }
    match session.press(core::Key::Approve) {
        core::Answer::Approved(request) => request,
        _ => panic!("the last page takes no approval"),
    }
}

/// One key for each claim is enough, and less memory than that is a refusal.
#[test]
fn memory_for_the_keys() {
    let (wallet, mut random) = (OurWallet::new(), Random(9));
    let mut checked = 0;
    while checked < 200 {
        let case = random.case(&wallet);
        let file = join(&case.maps);
        if expected_review(&file, &wallet).is_none() {
            continue;
        }
        let kinds = |map: &Map, kind: u8| map.iter().filter(|(k, _)| k[0] == kind).count();
        let inputs = expected(&file).unwrap().input.len();
        let (inputs, outputs) = case.maps[1..].split_at(inputs);
        let claims = inputs.iter().map(|m| kinds(m, INPUT_KEY)).sum::<usize>()
            + outputs.iter().map(|m| kinds(m, OUTPUT_KEY)).sum::<usize>();
        for (length, answer) in [(claims, None), (claims - 1, Some("KeySpaceTooSmall"))] {
            let mut space = vec![core::WalletKey::EMPTY; length];
            let psbt = accepted(core::Psbt::parse(&file));
            let review = core::Review::new(&wallet.curve, &wallet.core, psbt, &mut space);
            assert_eq!(review.err().map(name).as_deref(), answer);
        }
        checked += 1;
    }
}

const REVIEWS: usize = 30_000;
/// One review of so many goes on to a signed file, which takes longer.
const SIGNED: usize = 10;

/// Parts, which the test runner runs side by side.
fn random_reviews(seed: u64) {
    let mut random = Random(seed);
    let mut tally = Tally::new();
    let wallet = OurWallet::new();
    for i in 0..REVIEWS {
        let mut case = random.case(&wallet);
        if random.one_in(2) {
            random.spoil(&wallet, &mut case);
        }
        compare(&case, &wallet, &mut tally, i % SIGNED == 0);
    }
    println!("random reviews, seed {seed}: {tally:?}");
    assert!(tally["accepted"] > REVIEWS / 4, "{tally:?}");
    assert!(
        tally["accepted and signed"] > REVIEWS / SIGNED / 4,
        "{tally:?}"
    );
    assert!(tally["accepted, but signed already"] > 10, "{tally:?}");
    // Every reason that a review can give and that reading the file alone does not.
    for reason in [
        "NoOutputs DuplicateInput NoPreviousTransaction PreviousTransactionMismatch RelativeLock TimeLock",
        "PreviousOutputMissing AmountTooLarge OutputsExceedInputs WitnessUtxoMismatch",
        "UnexpectedSighashType InputNotOurs TwoClaims UnexpectedPath KeyMismatch",
        "ScriptMismatch NoAddress EmptyWitness",
    ]
    .iter()
    .flat_map(|line| line.split(' '))
    {
        assert!(tally.contains_key(reason), "{reason}: {tally:?}");
    }
}

#[test]
fn random_reviews_1() {
    random_reviews(1);
}

#[test]
fn random_reviews_2() {
    random_reviews(2);
}

#[test]
fn random_reviews_3() {
    random_reviews(3);
}

#[test]
fn random_reviews_4() {
    random_reviews(4);
}

/// Alternate witness-only, full and mixed files. Derive the expected keys
/// and signature bytes entirely in the other library.
#[test]
fn random_key_path_payments() {
    use bitcoin::key::TapTweak;
    use bitcoin::secp256k1::Keypair;
    use bitcoin::sighash::{Prevouts, TapSighashType};
    let secp = Secp256k1::new();
    let wallet = OurWallet::new();
    let mut rng = Random(371);
    let mut checked = 0;
    for round in 0..150 {
        let mixed = round % 3 == 2;
        let count = 1 + usize::from(mixed) + rng.below(4);
        let legacy = mixed.then(|| rng.below(count));
        let (mut inputs, mut coins, mut keys, mut maps) = (vec![], vec![], vec![], vec![vec![]]);
        for i in 0..count {
            let tap = Some(i) != legacy;
            let purpose = if tap { 86 } else { 84 };
            let path: DerivationPath = format!("m/{purpose}'/1'/0'/0/{}", rng.below(500))
                .parse()
                .unwrap();
            let private = wallet.root.derive_priv(&secp, &path).unwrap().private_key;
            let key = Keypair::from_secret_key(&secp, &private);
            let mut origin = wallet.fingerprint.to_vec();
            for child in &path {
                origin.extend(u32::from(*child).to_le_bytes());
            }
            let mut map = vec![];
            let script_pubkey = if tap {
                let x = key.x_only_public_key().0;
                origin.insert(0, 0);
                map.push((vec![0x17], x.serialize().to_vec()));
                map.push(([&[0x16][..], &x.serialize()].concat(), origin));
                Address::p2tr(&secp, x, None, Network::Testnet).script_pubkey()
            } else {
                let pk = key.public_key().serialize();
                map.push(([&[INPUT_KEY][..], &pk].concat(), origin));
                own_script(&pk)
            };
            let coin = TxOut {
                value: Amount::from_sat(50_000 + rng.below(10000) as u64),
                script_pubkey,
            };
            let txid = Txid::from_byte_array(rng.bytes());
            let older = rng.input(OutPoint { txid, vout: 0 });
            let older = rng.transaction(vec![older], vec![coin.clone()]);
            inputs.push(rng.input(OutPoint {
                txid: older.compute_txid(),
                vout: 0,
            }));
            if round % 3 != 0 {
                map.push((vec![PREVIOUS], serialize(&older)));
            }
            if round % 3 == 0 || rng.one_in(2) {
                map.push((vec![WITNESS_UTXO], serialize(&coin)));
            }
            if rng.one_in(2) {
                map.push((vec![SIGHASH_TYPE], u32::from(!tap).to_le_bytes().to_vec()));
            }
            keys.push(key);
            coins.push(coin);
            maps.push(map);
        }
        let pay = TxOut {
            value: Amount::from_sat(48_000 * count as u64),
            script_pubkey: own_script(&rng.bytes::<33>()),
        };
        let tx = rng.payment(inputs, vec![pay]);
        maps[0].push((vec![UNSIGNED_TX], serialize(&tx)));
        maps.push(vec![]);
        // No mixed payment may rely on a standalone output, even for
        // the Taproot input. A transaction supplied alongside it must agree.
        let refuses = |maps: &[Map]| {
            let bytes = join(maps);
            let mut memory = vec![core::WalletKey::EMPTY; count + 1];
            assert!(core::Review::new(
                &wallet.curve,
                &wallet.core,
                accepted(core::Psbt::parse(&bytes)),
                &mut memory
            )
            .is_err());
        };
        if let Some(old) = legacy {
            for i in [old, (old + 1) % count] {
                let mut missing = maps.clone();
                missing[i + 1].retain(|(k, _)| k[0] != PREVIOUS && k[0] != WITNESS_UTXO);
                missing[i + 1].push((vec![WITNESS_UTXO], serialize(&coins[i])));
                refuses(&missing);
            }
        } else {
            for field in [0x14, 0x15, 0x18, SIGHASH_TYPE] {
                let mut invalid = maps.clone();
                invalid[1].retain(|(k, _)| k[0] != field);
                invalid[1].push((vec![field], 1u32.to_le_bytes().to_vec()));
                refuses(&invalid);
            }
            if round % 3 == 1 {
                let mut lie = maps.clone();
                lie[1].retain(|(k, _)| k[0] != WITNESS_UTXO);
                let mut coin = serialize(&coins[0]);
                coin[0] ^= 1;
                lie[1].push((vec![WITNESS_UTXO], coin));
                refuses(&lie);
            }
        }
        let file = join(&maps);
        let mut memory = vec![core::WalletKey::EMPTY; count + 1];
        let review = accepted(core::Review::new(
            &wallet.curve,
            &wallet.core,
            accepted(core::Psbt::parse(&file)),
            &mut memory,
        ));
        let request = approve(review);
        let mut cache = SighashCache::new(&tx);
        for (i, key) in keys.iter().enumerate() {
            let got = accepted(request.to_sign(i));
            let pair = if legacy == Some(i) {
                let coin = &coins[i];
                let d = cache
                    .p2wpkh_signature_hash(
                        i,
                        &coin.script_pubkey,
                        coin.value,
                        EcdsaSighashType::All,
                    )
                    .unwrap()
                    .to_byte_array();
                assert_eq!(got.digest, d);
                let sig = secp.sign_ecdsa(&Message::from_digest(d), &key.secret_key());
                let mut bytes = sig.serialize_der().to_vec();
                bytes.push(1);
                (
                    [&[SIGNATURE][..], &key.public_key().serialize()].concat(),
                    bytes,
                )
            } else {
                let d = cache
                    .taproot_key_spend_signature_hash(
                        i,
                        &Prevouts::All(&coins),
                        TapSighashType::Default,
                    )
                    .unwrap()
                    .to_byte_array();
                assert_eq!(got.digest, d);
                let tweaked = key.tap_tweak(&secp, None).to_keypair();
                let sig =
                    secp.sign_schnorr_with_aux_rand(&Message::from_digest(d), &tweaked, &[0; 32]);
                (vec![0x13], sig.as_ref().to_vec())
            };
            maps[i + 1].push(pair);
            checked += 1;
        }
        let expected = join(&maps);
        let mut out = vec![0; expected.len()];
        let mut space = vec![core::Signature::EMPTY; count];
        assert_eq!(
            accepted(request.sign(&wallet.curve, &mut space, &mut out)),
            out.len()
        );
        assert_eq!(out, expected);
        assert!(Psbt::deserialize(&out).is_ok());
        let again = accepted(core::Review::new(
            &wallet.curve,
            &wallet.core,
            accepted(core::Psbt::parse(&out)),
            &mut memory,
        ));
        assert!(matches!(
            approve(again).sign(&wallet.curve, &mut space, &mut vec![0; 2 * out.len()]),
            Err(core::Refusal::AlreadySigned)
        ));
    }
    println!("random key path payments: {{files: 150, inputs: {checked}}}");
}
