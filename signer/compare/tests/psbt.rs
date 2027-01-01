//! Which PSBT files are accepted, against the `bitcoin` crate, on official and on random files.
//!
//! The crate also checks the content of fields that the core does not read, such as partial
//! signatures. The core keeps those fields unread. So the crate is asked about the file without
//! them, and about the file as it is.

use bitcoin::consensus::{deserialize, serialize};
use bitcoin::hashes::Hash;
use bitcoin::hex::FromHex;
use bitcoin::{OutPoint, Psbt, Transaction, Txid};
use oxivault_signer_core as core;

mod common;
use common::*;

fn same(ours: &core::UnsignedTransaction, theirs: &Transaction) -> bool {
    ours.version() == theirs.version.0 as u32
        && ours.lock_time() == theirs.lock_time.to_consensus_u32()
        && ours.input_count() == theirs.input.len()
        && ours.output_count() == theirs.output.len()
        && theirs.input.iter().enumerate().all(|(i, b)| {
            let a = ours.input(i).ok().unwrap();
            a.txid == b.previous_output.txid.to_byte_array()
                && a.vout == b.previous_output.vout
                && a.sequence == b.sequence.0
        })
        && theirs.output.iter().enumerate().all(|(i, b)| {
            let a = ours.output(i).ok().unwrap();
            a.amount == b.value.to_sat() && a.script == b.script_pubkey.as_bytes()
        })
}

fn compare(file: &[u8], tally: &mut Tally) -> bool {
    let theirs = expected(file);
    if let (Ok(whole), Some(maps)) = (Psbt::deserialize(file), split(file)) {
        let tx = whole.unsigned_tx;
        if (1..=64).contains(&tx.input.len())
            && tx.output.len() <= 64
            && maps.len() == 1 + tx.input.len() + tx.output.len()
            && maps.iter().all(types_readable)
            && v0_fields(&maps, tx.input.len())
        {
            assert!(theirs.is_some(), "{file:02x?}");
        }
    }
    let answer = match (core::Psbt::parse(file), theirs) {
        (Ok(ours), Some(theirs)) => {
            assert!(same(&ours.transaction(), &theirs), "{file:02x?}");
            "accepted".into()
        }
        (Err(refusal), None) => name(refusal),
        (ours, theirs) => panic!(
            "ours {:?}, theirs {}: {file:02x?}",
            ours.err().map(name),
            theirs.is_some()
        ),
    };
    let accepted = answer == "accepted";
    *tally.entry(answer).or_default() += 1;
    accepted
}

/// The files of BIP-174 that are invalid only because of fields that the core does not read.
const UNREAD: [&str; 11] = [
    "PSBT with invalid input witness utxo typed key",
    "PSBT with invalid pubkey length for input partial signature typed key",
    "PSBT with invalid redeemscript typed key",
    "PSBT with invalid witnessscript typed key",
    "PSBT with invalid pubkey in input BIP 32 derivation paths typed key",
    "PSBT with invalid non-witness utxo typed key",
    "PSBT with invalid final scriptsig typed key",
    "PSBT with invalid final script witness typed key",
    "PSBT with invalid pubkey in output BIP 32 derivation paths typed key",
    "PSBT with invalid output redeemScript typed key",
    "PSBT with invalid output witnessScript typed key",
];

fn official_files(path: &str) -> Vec<(String, Vec<u8>, String)> {
    let text = std::fs::read_to_string(path).unwrap();
    text.lines()
        .map(|line| {
            let mut parts = line.splitn(3, ' ');
            let kind = parts.next().unwrap().into();
            let file = Vec::from_hex(parts.next().unwrap()).unwrap();
            (kind, file, parts.next().unwrap_or("").into())
        })
        .collect()
}

#[test]
fn official_psbts() {
    let mut tally = Tally::new();
    for (kind, file, case) in official_files("data/bip174.txt") {
        let accepted = compare(&file, &mut tally);
        // The core does not sign for a transaction without inputs.
        let expected = match kind.as_str() {
            "invalid" => UNREAD.contains(&case.as_str()),
            _ => !case.contains("0 inputs"),
        };
        assert_eq!(accepted, expected, "{kind}: {case}");
    }
    println!("official psbts: {tally:?}");
}

/// A random file for a random transaction, with fields of any type.
fn random_file(random: &mut Random) -> Vec<Map> {
    let inputs: Vec<_> = (0..random.count())
        .map(|_| {
            let txid = Txid::from_byte_array([random.next() as u8; 32]);
            let vout = random.next() as u32;
            random.input(OutPoint { txid, vout })
        })
        .collect();
    let outputs: Vec<_> = (0..random.count()).map(|_| random.output()).collect();
    let tx = random.transaction(inputs, outputs);
    let mut maps = vec![Map::new(); 1 + tx.input.len() + tx.output.len()];
    for map in &mut maps {
        for _ in 0..random.below(4) {
            // One and three byte types, more than one field of a type, and a type of the core's.
            let mut key = match random.below(20) {
                0 => vec![UNSIGNED_TX],
                1 => vec![VERSION],
                2 => vec![0xfd, 0xfd + random.below(3) as u8, random.below(2) as u8],
                _ => vec![1 + random.below(0xf9) as u8],
            };
            key.extend((0..random.below(3)).map(|_| random.below(2) as u8));
            map.push((key, random.script().into_bytes()));
        }
    }
    let at = random.below(maps[0].len() + 1);
    maps[0].insert(at, (vec![UNSIGNED_TX], serialize(&tx)));
    if random.one_in(3) {
        let version = [0, 0, 0, 0, 0, 0, 1, 2, 3][random.below(9)];
        maps[0].push((vec![VERSION], vec![version, 0, 0, 0]));
    }
    maps
}

/// Changes the maps, so that the framing stays right.
fn spoil(random: &mut Random, maps: &mut Vec<Map>) {
    let i = random.below(maps.len());
    match random.below(6) {
        0 => drop(maps.remove(i)),
        1 => maps.insert(i, maps[i].clone()),
        2 if !maps[i].is_empty() => {
            let pair = maps[i][random.below(maps[i].len())].clone();
            maps[i].push(pair);
        }
        3 => maps[0].retain(|(key, _)| key[..] != [UNSIGNED_TX]),
        4 => maps[0].push((vec![UNSIGNED_TX, 1], vec![])),
        _ => {
            for (key, value) in &mut maps[0] {
                if key[..] == [UNSIGNED_TX] {
                    random.damage(value);
                }
            }
        }
    }
}

const FILES: usize = 60_000;

fn random_files(seed: u64) {
    let mut random = Random(seed);
    let mut tally = Tally::new();
    for _ in 0..FILES {
        let mut maps = random_file(&mut random);
        if random.one_in(3) {
            spoil(&mut random, &mut maps);
        }
        let mut file = join(&maps);
        assert_eq!(split(&file), Some(maps));
        if random.one_in(4) {
            random.damage(&mut file);
        }
        compare(&file, &mut tally);
    }
    println!("random psbts, seed {seed}: {tally:?}");
    assert!(tally["accepted"] > FILES / 4, "{tally:?}");
    // These seeds also reach version 2 with missing fields.
    assert_eq!(tally.len(), 16, "{tally:?}");
}

#[test]
fn random_files_1() {
    random_files(1);
}

#[test]
fn random_files_2() {
    random_files(2);
}

/// Uses the reader of transactions too, so that both agree on what a transaction is.
#[test]
fn official_transactions_in_files() {
    let mut tally = Tally::new();
    for bytes in official() {
        let Ok(tx) = deserialize::<Transaction>(&bytes) else {
            continue;
        };
        for tx in [unsigned(&tx), tx] {
            let mut maps = vec![Map::new(); 1 + tx.input.len() + tx.output.len()];
            maps[0].push((vec![UNSIGNED_TX], serialize(&tx)));
            compare(&join(&maps), &mut tally);
        }
    }
    println!("official transactions in files: {tally:?}");
    assert!(tally["accepted"] > 100, "{tally:?}");
}

#[test]
fn bip370() {
    for (kind, file, case) in official_files("data/bip370.txt") {
        let result = core::Psbt::parse(&file);
        match kind.as_str() {
            "invalid" => assert!(result.is_err(), "{case}"),
            "modifiable" => assert!(matches!(result, Err(core::Refusal::Modifiable)), "{case}"),
            "valid" => assert!(result.is_ok(), "{case}"),
            lock => assert_eq!(
                accepted(result).transaction().lock_time(),
                lock.parse::<u32>().unwrap(),
                "{case}"
            ),
        }
    }
}
