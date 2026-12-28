//! The exported descriptor against the `bitcoin` and `miniscript` crates.

use bip39::Mnemonic;
use bitcoin::bip32::{ChildNumber, DerivationPath, Xpriv, Xpub};
use bitcoin::secp256k1::Secp256k1;
use bitcoin::{Address, CompressedPublicKey, Network, ScriptBuf};
use miniscript::{Descriptor, DescriptorPublicKey};
use oxivault_signer_core::{receiving_address, Master, Refusal};
use oxivault_signer_screen::{checksum, descriptor, descriptor_for};

mod common;
use common::*;

/// The descriptor in BIP-380 with its checksum, one from Bitcoin Core's documentation, and a character
/// that descriptors do not have.
#[test]
fn official_checksums() {
    let checksum = |text: &str| {
        let sum = checksum(text.as_bytes())?;
        Some(String::from_utf8(sum.to_vec()).unwrap())
    };
    assert_eq!(checksum("raw(deadbeef)").as_deref(), Some("89f8spxm"));
    let key = "02c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5";
    let wpkh = format!("wpkh({key})");
    let known: Descriptor<bitcoin::PublicKey> = wpkh.parse().unwrap();
    let known = known.to_string();
    assert_eq!(checksum(&wpkh).as_deref(), known.split('#').nth(1));
    assert_eq!(checksum("raw(é)"), None);
}

#[test]
fn random_accounts() {
    let secp = Secp256k1::new();
    let mut random = Random(11);
    for round in 0..200 {
        let mut entropy = [0; 32];
        entropy.fill_with(|| random.next() as u8);
        let words = Mnemonic::from_entropy(&entropy[..16 + 4 * (round % 5)]).unwrap();
        let passphrase = ["", "a passphrase"][round % 2];
        let account = [0, 1, random.next() as u32 >> 1, (1 << 31) - 1][round % 4];
        let curve = &oxivault_signer_curve::Secp256k1;
        let master = accepted(Master::from_words(
            curve,
            words.to_string().as_bytes(),
            passphrase.as_bytes(),
        ));
        for (tap, kind, purpose) in [(false, "wpkh", 84), (true, "tr", 86)] {
            let text = accepted(descriptor_for(curve, &master, tap, account));
            let text = String::from_utf8(text.as_bytes().to_vec()).unwrap();

            let root = Xpriv::new_master(Network::Testnet, &words.to_seed(passphrase)).unwrap();
            let hardened = |n| ChildNumber::from_hardened_idx(n).unwrap();
            let path =
                DerivationPath::from(vec![hardened(purpose), hardened(1), hardened(account)]);
            let key = Xpub::from_priv(&secp, &root.derive_priv(&secp, &path).unwrap());
            let origin = format!("{}/{purpose}h/1h/{account}h", root.fingerprint(&secp));
            assert!(text.starts_with(&format!("{kind}([{origin}]{key}/<0;1>/*)#")));

            // The crate checks the checksum, and finds the same scripts in both branches.
            let parsed: Descriptor<DescriptorPublicKey> = text.parse().unwrap();
            let branches = parsed.into_single_descriptors().unwrap();
            assert_eq!(branches.len(), 2);
            for (branch, change) in branches.iter().zip(0..) {
                let index = [0, 1, 19, random.next() as u32 >> 1, (1 << 31) - 1][round % 5];
                let steps = [change, index].map(|n| ChildNumber::from_normal_idx(n).unwrap());
                let ours = CompressedPublicKey(key.derive_pub(&secp, &steps).unwrap().public_key);
                let theirs = branch.at_derivation_index(index).unwrap().script_pubkey();
                let expected = if tap {
                    ScriptBuf::new_p2tr(&secp, ours.0.x_only_public_key().0, None)
                } else {
                    ScriptBuf::new_p2wpkh(&ours.wpubkey_hash())
                };
                assert_eq!(theirs, expected);
                if change == 0 {
                    let address = Address::from_script(&expected, Network::Testnet).unwrap();
                    assert_eq!(
                        accepted(receiving_address(curve, &master, tap, account, index)).as_bytes(),
                        address.to_string().as_bytes()
                    );
                }
            }
        }
    }
}

#[test]
fn refuses_a_hardened_account() {
    let words = b"legal winner thank year wave sausage worth useful legal winner thank yellow";
    let curve = &oxivault_signer_curve::Secp256k1;
    let master = accepted(Master::from_words(curve, words, b""));
    let answer = descriptor(curve, &master, 1 << 31);
    assert_eq!(answer.err().map(name).as_deref(), Some("UnexpectedPath"));
    for tap in [false, true] {
        for (account, index) in [(1 << 31, 0), (0, 1 << 31), (0, u32::MAX)] {
            assert!(matches!(
                receiving_address(curve, &master, tap, account, index),
                Err(Refusal::UnexpectedPath)
            ));
        }
    }
}
