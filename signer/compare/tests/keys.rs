//! The wallet's keys against BIP-32's test vectors and against the `bitcoin` crate.

use bitcoin::bip32::{ChildNumber, DerivationPath, Xpriv, Xpub};
use bitcoin::hex::FromHex;
use bitcoin::secp256k1::Secp256k1 as Library;
use bitcoin::{base58, Network};
use oxivault_signer_core::{KeyPath, Master, PrivateKey, Refusal};
use oxivault_signer_curve::Secp256k1;

mod common;
use common::{accepted, Random};

/// The file holds the seed, and for each path the extended public and private key.
#[test]
fn official_keys() {
    let text = include_str!("../data/bip32.json");
    let vectors: Vec<(String, Vec<[String; 3]>)> = serde_json::from_str(text).unwrap();
    let mut checked = 0;
    for (seed, chain) in vectors {
        let seed: Vec<u8> = Vec::from_hex(&seed).unwrap();
        for [path, public, private] in chain {
            let mut key = accepted(PrivateKey::master(&Secp256k1, &seed));
            for step in path.split('/').skip(1) {
                let number = match step.strip_suffix('h') {
                    Some(hardened) => hardened.parse::<u32>().unwrap() + (1 << 31),
                    None => step.parse().unwrap(),
                };
                key = accepted(key.child(&Secp256k1, number));
            }
            // Bytes 13 to 45 are the chain code, and the key follows.
            let public = base58::decode_check(&public).unwrap();
            assert_eq!(key.chain_code(), public[13..45]);
            assert_eq!(accepted(key.public_key(&Secp256k1)), public[45..]);
            // The core never gives out a private key, so its public key stands for it.
            let private = Xpriv::decode(&base58::decode_check(&private).unwrap()).unwrap();
            let expected = Xpub::from_priv(&Library::new(), &private);
            assert_eq!(expected.public_key.serialize(), public[45..]);
            checked += 1;
        }
    }
    println!("official extended keys: {{checked: {checked}}}");
    assert_eq!(checked, 17);
}

/// Seed words, passphrase and path at random: the same keys, chain codes and fingerprint.
#[test]
fn random_keys() {
    let library = Library::new();
    let mut random = Random(32);
    for case in 0..500 {
        let entropy: Vec<u8> = (0..16 + 4 * (case % 5))
            .map(|_| random.next() as u8)
            .collect();
        let words = bip39::Mnemonic::from_entropy(&entropy).unwrap();
        let passphrase = "x".repeat(random.below(9));
        let words_given = words.to_string();
        let master = accepted(Master::from_words(
            &Secp256k1,
            words_given.as_bytes(),
            passphrase.as_bytes(),
        ));
        let expected = Xpriv::new_master(Network::Testnet, &words.to_seed(&passphrase)).unwrap();
        assert_eq!(
            master.fingerprint(),
            expected.fingerprint(&library).to_bytes()
        );
        for _ in 0..4 {
            let path = KeyPath {
                taproot: random.one_in(2),
                account: random.next() as u32 >> (1 + random.below(31)),
                change: random.below(2) == 1,
                index: random.next() as u32 >> (1 + random.below(31)),
            };
            let steps: DerivationPath = vec![
                ChildNumber::from_hardened_idx(if path.taproot { 86 } else { 84 }).unwrap(),
                ChildNumber::from_hardened_idx(1).unwrap(),
                ChildNumber::from_hardened_idx(path.account).unwrap(),
                ChildNumber::from_normal_idx(path.change as u32).unwrap(),
                ChildNumber::from_normal_idx(path.index).unwrap(),
            ]
            .into();
            let expected = expected.derive_priv(&library, &steps).unwrap();
            let expected = Xpub::from_priv(&library, &expected);
            let key = accepted(master.key(&Secp256k1, path));
            assert_eq!(
                accepted(key.public_key(&Secp256k1)),
                expected.public_key.serialize()
            );
            assert_eq!(key.chain_code(), expected.chain_code.to_bytes());
        }
    }
}

/// Accounts and indexes from 2^31 on would be hardened steps that nobody asked for.
#[test]
fn hardened_numbers_are_refused() {
    let words = "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon \
                 abandon about";
    let master = accepted(Master::from_words(&Secp256k1, words.as_bytes(), b""));
    let path = |account, index| KeyPath {
        taproot: false,
        account,
        change: false,
        index,
    };
    for path in [path(1 << 31, 0), path(0, 1 << 31), path(u32::MAX, 0)] {
        assert!(matches!(
            master.key(&Secp256k1, path),
            Err(Refusal::UnexpectedPath)
        ));
    }
    assert!(master
        .key(&Secp256k1, path((1 << 31) - 1, (1 << 31) - 1))
        .is_ok());
}
