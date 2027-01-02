//! Reviews, digests and signed files against the `bitcoin` crate.
//!
//! The theorems say which files are accepted, and `../hostile/src/payment.rs` reads the same rules a second time. Here
//! are the official transactions, and payments whose keys, digests and signatures another library makes.

use bitcoin::bip32::{DerivationPath, Xpriv};
use bitcoin::consensus::{deserialize, serialize};
use bitcoin::hashes::Hash;
use bitcoin::secp256k1::{Message, Secp256k1};
use bitcoin::sighash::{EcdsaSighashType, SighashCache};
use bitcoin::transaction::Version;
use bitcoin::{
    absolute, Address, Amount, Network, OutPoint, Psbt, ScriptBuf, Transaction, TxIn, TxOut, Txid,
    WPubkeyHash, Witness,
};
use oxivault_signer_core as core;
use oxivault_signer_curve as curve;

mod common;
#[path = "common/v2.rs"]
mod v2;
use common::*;

const PREVIOUS: u8 = 0x00;
const WITNESS_UTXO: u8 = 0x01;
const SIGHASH_TYPE: u8 = 0x03;
const INPUT_KEY: u8 = 0x06;
const SIGNATURE: u8 = 0x02;

/// The same words for the core and for the `bitcoin` crate, which says what the keys must be.
struct OurWallet {
    curve: curve::Secp256k1,
    core: core::Master,
    root: Xpriv,
    fingerprint: [u8; 4],
}

const WORDS: &str = "legal winner thank year wave sausage worth useful legal winner thank yellow";

impl OurWallet {
    fn new() -> Self {
        let curve = curve::Secp256k1;
        let core = accepted(core::Master::from_words(&curve, WORDS.as_bytes(), b""));
        let seed = bip39::Mnemonic::parse(WORDS).unwrap().to_seed("");
        let root = Xpriv::new_master(Network::Testnet, &seed).unwrap();
        OurWallet {
            curve,
            core,
            root,
            fingerprint: root.fingerprint(&Secp256k1::new()).to_bytes(),
        }
    }
}

fn own_script(public_key: &[u8]) -> ScriptBuf {
    ScriptBuf::new_p2wpkh(&WPubkeyHash::hash(public_key))
}

/// Each official transaction, with its witness data and without, as the previous transaction of one
/// that spends its first output. Its scripts are not the wallet's, so the answer is `InputNotOurs`, or
/// `WorthlessCoin` for an output of zero. Both come after the check of the ID.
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
            output: vec![TxOut {
                value: Amount::ZERO,
                script_pubkey: own_script(&[]),
            }],
        };
        for previous in [previous, plain] {
            let global = vec![(vec![UNSIGNED_TX], serialize(&tx))];
            let input = vec![(vec![PREVIOUS], serialize(&previous))];
            let file = join(&[global, input, vec![]]);
            let psbt = accepted(core::Psbt::parse(&file));
            let review = core::Review::new(&wallet.curve, &wallet.core, psbt, &mut []);
            let answer = review.err().map_or("accepted".into(), name);
            let coin = previous.output.first();
            let worthless = coin.is_some_and(|coin| coin.value == Amount::ZERO);
            assert_eq!(answer == "WorthlessCoin", worthless, "{answer}");
            *tally.entry(answer).or_default() += 1;
        }
    }
    println!("official previous transactions: {tally:?}");
    let checked = tally["InputNotOurs"] + tally["WorthlessCoin"];
    assert!(checked > 300, "{tally:?}");
}

impl Random {
    /// Delays in blocks and none, with the borders of both, and no lock by time.
    fn payment(&mut self, inputs: Vec<TxIn>, outputs: Vec<TxOut>) -> Transaction {
        let mut tx = self.transaction(inputs, outputs);
        tx.lock_time =
            absolute::LockTime::from_consensus(tx.lock_time.to_consensus_u32() % 500_000_000);
        for input in &mut tx.input {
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
}

/// Reads every page and approves.
fn approve(review: core::Review<'_>) -> (core::SigningRequest<'_>, Vec<Vec<u8>>) {
    let mut rows = vec![];
    let mut session = accepted(core::Session::new(review));
    for i in 1..=session.page_count() {
        let page = accepted(session.page());
        rows.push(page.title.as_bytes().to_vec());
        rows.extend(page.rows.map(|r| r.as_bytes().to_vec()));
        if i == session.page_count() {
            break;
        }
        let core::Answer::Reading(next) = session.press(core::Key::Next) else {
            panic!("the review ends early");
        };
        session = next;
    }
    match session.press(core::Key::Approve) {
        core::Answer::Approved(request) => (request, rows),
        _ => panic!("the last page takes no approval"),
    }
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
        // One key for each claim is enough, and less memory than that is a refusal.
        let mut memory = vec![core::WalletKey::EMPTY; count];
        let few = core::Review::new(
            &wallet.curve,
            &wallet.core,
            accepted(core::Psbt::parse(&file)),
            &mut memory[1..],
        );
        assert_eq!(few.err().map(name).as_deref(), Some("KeySpaceTooSmall"));
        let review = accepted(core::Review::new(
            &wallet.curve,
            &wallet.core,
            accepted(core::Psbt::parse(&file)),
            &mut memory,
        ));
        let (request, pages) = approve(review);
        let mut second = maps.clone();
        v2::encode(&tx, &mut second);
        let bytes = join(&second);
        let mut keys2 = vec![core::WalletKey::EMPTY; count];
        let (request2, pages2) = approve(accepted(core::Review::new(
            &wallet.curve,
            &wallet.core,
            accepted(core::Psbt::parse(&bytes)),
            &mut keys2,
        )));
        assert_eq!(pages, pages2);
        let mut cache = SighashCache::new(&tx);
        for (i, key) in keys.iter().enumerate() {
            let got = accepted(request.to_sign(i));
            assert_eq!(got.digest, accepted(request2.to_sign(i)).digest);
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
            second[i + 1].push(pair.clone());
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
        let expected = join(&second);
        out.resize(expected.len(), 0);
        assert_eq!(
            accepted(request2.sign(&wallet.curve, &mut space, &mut out)),
            out.len()
        );
        assert_eq!(out, expected);
        let again = accepted(core::Review::new(
            &wallet.curve,
            &wallet.core,
            accepted(core::Psbt::parse(&out)),
            &mut memory,
        ));
        assert!(matches!(
            approve(again)
                .0
                .sign(&wallet.curve, &mut space, &mut vec![0; 2 * out.len()]),
            Err(core::Refusal::AlreadySigned)
        ));
    }
    println!("random key path payments: {{files: 150, inputs: {checked}}}");
}
