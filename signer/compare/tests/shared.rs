//! Descriptor encoding and public child derivation against independent libraries. Payments from a shared wallet are
//! compared by the target `shared` of `../../hostile`.

use bitcoin::bip32::{ChildNumber, Xpriv, Xpub};
use bitcoin::secp256k1::Secp256k1 as Context;
use bitcoin::NetworkKind;
use miniscript::descriptor::checksum::Engine;
use oxivault_signer_core::{descriptor_checksum, Descriptor, Refusal};
use oxivault_signer_curve::Secp256k1;

mod common;
use common::{accepted, name, Random};

fn checksummed(body: &str) -> String {
    let mut engine = Engine::new();
    engine.input(body).unwrap();
    let check = engine.checksum();
    assert_eq!(
        descriptor_checksum(body.as_bytes())
            .as_ref()
            .map(|c| &c[..]),
        Some(check.as_bytes())
    );
    format!("{body}#{check}")
}

#[test]
fn descriptor_and_public_children() {
    let secp = Context::new();
    let mut random = Random(389);
    for i in 0..100 {
        let count = 2 + i % 4;
        let required = 2 + i % (count - 1);
        let keys: Vec<_> = (0..count)
            .map(|_| {
                Xpub::from_priv(
                    &secp,
                    &Xpriv::new_master(NetworkKind::Test, &random.bytes::<32>()).unwrap(),
                )
            })
            .collect();
        let signers = keys
            .iter()
            .map(|key| format!("[{}]{key}/<0;1>/*", key.fingerprint()))
            .collect::<Vec<_>>();
        let body = format!("wsh(sortedmulti({required},{}))", signers.join(","));
        let descriptor = checksummed(&body);
        let decoded = accepted(Descriptor::read(&Secp256k1, descriptor.as_bytes()));
        assert_eq!(decoded.threshold(), (required as u8, count));
        for (position, key) in keys.iter().enumerate() {
            let (fingerprint, origin, tpub) = decoded.signer(position).unwrap();
            assert_eq!(fingerprint, *key.fingerprint().as_bytes());
            assert_eq!(tpub, key.to_string().as_bytes());
            assert_eq!(origin, key.fingerprint().to_string().as_bytes());
            for branch in [false, true] {
                let index = random.next() as u32 & 0x7fff_ffff;
                let path = [branch as u32, index].map(|n| ChildNumber::from_normal_idx(n).unwrap());
                let expected = key.derive_pub(&secp, &path).unwrap().public_key.serialize();
                assert_eq!(
                    accepted(decoded.public_child(&Secp256k1, position, branch, index)),
                    expected
                );
            }
        }
    }
}

#[test]
fn official_public_derivation_steps() {
    let vectors: Vec<(String, Vec<[String; 3]>)> =
        serde_json::from_str(include_str!("../data/bip32.json")).unwrap();
    let secp = Context::new();
    let other = Xpub::from_priv(
        &secp,
        &Xpriv::new_master(NetworkKind::Test, &[42; 32]).unwrap(),
    );
    for (vector, parent_index, branch) in [(0, 1, 1), (1, 0, 0), (1, 2, 1)] {
        let chain = &vectors[vector].1;
        let [parent_path, parent, _] = &chain[parent_index];
        let mut parent: Xpub = parent.parse().unwrap();
        parent.network = NetworkKind::Test;
        let child: Xpub = chain[parent_index + 1][1].parse().unwrap();
        assert_eq!(
            parent
                .derive_pub(&secp, &[ChildNumber::Normal { index: branch }])
                .unwrap()
                .public_key,
            child.public_key
        );
        let origin = &parent_path[1..];
        let body = format!(
            "wsh(sortedmulti(2,[11111111{origin}]{parent}/<0;1>/*,[22222222]{other}/<0;1>/*))"
        );
        let text = checksummed(&body);
        let decoded = accepted(Descriptor::read(&Secp256k1, text.as_bytes()));
        let expected = child
            .derive_pub(&secp, &[ChildNumber::Normal { index: 37 }])
            .unwrap();
        assert_eq!(
            accepted(decoded.public_child(&Secp256k1, 0, branch == 1, 37)),
            expected.public_key.serialize()
        );
    }
}

#[test]
fn descriptor_refusals() {
    let secp = Context::new();
    let a = Xpub::from_priv(
        &secp,
        &Xpriv::new_master(NetworkKind::Test, &[1; 32]).unwrap(),
    );
    let b = Xpub::from_priv(
        &secp,
        &Xpriv::new_master(NetworkKind::Test, &[2; 32]).unwrap(),
    );
    let body = |m, origin: &str, key: &str| {
        format!("wsh(sortedmulti({m},[00000000]{a}/<0;1>/*,[{origin}]{key}/<0;1>/*))")
    };
    let mut invalid = b.encode();
    invalid[45..].fill(0xff);
    let bad_point = bitcoin::base58::encode_check(&invalid);
    let bad_checksum = format!("{}#qqqqqqqq", body(2, "12345678", &b.to_string()));
    for (text, expected) in [
        (
            checksummed(&body(1, "12345678", &b.to_string())),
            Refusal::DescriptorThreshold,
        ),
        (
            checksummed(&body(2, "12345678/0h", &b.to_string())),
            Refusal::DescriptorOrigin,
        ),
        (
            checksummed(&body(2, "12345678", &a.to_string())),
            Refusal::DuplicateSigner,
        ),
        (
            checksummed(&body(2, "12345678", &bad_point)),
            Refusal::DescriptorExtendedKey,
        ),
        (bad_checksum, Refusal::DescriptorChecksum),
    ] {
        assert!(
            Descriptor::read(&Secp256k1, text.as_bytes()).err() == Some(expected),
            "expected {}",
            name(expected)
        );
    }
    assert_eq!(descriptor_checksum(b"raw(deadbeef)"), Some(*b"89f8spxm"));
}

const WORDS: &[u8] = b"legal winner thank year wave sausage worth useful legal winner thank yellow";
const PASSPHRASE: &[u8] = b"TREZOR";

fn descriptor_body(
    keys: &[Xpub],
    fingerprints: &[bitcoin::bip32::Fingerprint],
    required: usize,
    account: u32,
) -> String {
    let signers = keys
        .iter()
        .zip(fingerprints)
        .map(|(key, fp)| format!("[{fp}/48h/1h/{account}'/2h]{key}/<0;1>/*"))
        .collect::<Vec<_>>();
    format!("wsh(sortedmulti({required},{}))", signers.join(","))
}

fn accounts(account: u32, signers: usize) -> (Vec<Xpub>, Vec<bitcoin::bip32::Fingerprint>) {
    let secp = Context::new();
    let path = [48, 1, account, 2].map(|n| ChildNumber::from_hardened_idx(n).unwrap());
    let seed = accepted(oxivault_signer_core::seed_from_words(WORDS, PASSPHRASE));
    (0..signers)
        .map(|i| {
            let other = [i as u8; 32];
            let seed = if i == 0 { seed.as_slice() } else { &other };
            let root = Xpriv::new_master(NetworkKind::Test, seed).unwrap();
            (
                Xpub::from_priv(&secp, &root.derive_priv(&secp, &path).unwrap()),
                root.fingerprint(&secp),
            )
        })
        .unzip()
}

#[test]
fn wallet_approval_and_sorted_scripts() {
    use miniscript::{Descriptor as Reference, DescriptorPublicKey};
    use oxivault_signer_core::{Key, Master, WalletAnswer, WalletPage, WalletSession};
    let master = accepted(Master::from_words(&Secp256k1, WORDS, PASSPHRASE));
    for (required, signers) in [(2, 2), (2, 3), (3, 5)] {
        let account = signers as u32;
        let (keys, fprs) = accounts(account, signers);
        let text = checksummed(&descriptor_body(&keys, &fprs, required, account));
        let mut session = accepted(WalletSession::new(&Secp256k1, &master, text.as_bytes()));
        let (mut seen, mut warned) = (0, false);
        for _ in 1..session.page_count() {
            match accepted(session.page()) {
                WalletPage::Signer {
                    this_device,
                    number,
                    tpub,
                    ..
                } => {
                    assert_eq!(tpub, keys[number - 1].to_string().as_bytes());
                    assert_eq!(this_device, number == 1);
                    seen += 1;
                }
                WalletPage::AllSignersRequired => warned = true,
                _ => {}
            }
            let WalletAnswer::Reading(same) = session.press(Key::Approve) else {
                panic!("early approval");
            };
            let WalletAnswer::Reading(next) = same.press(Key::Next) else {
                panic!("next page");
            };
            session = next;
        }
        assert_eq!((seen, warned), (signers, required == signers));
        assert!(matches!(accepted(session.page()), WalletPage::Approve));
        let WalletAnswer::Approved(wallet) = session.press(Key::Approve) else {
            panic!("last page did not approve");
        };
        let branches = text
            .parse::<Reference<DescriptorPublicKey>>()
            .unwrap()
            .into_single_descriptors()
            .unwrap();
        for (branch, descriptor) in branches.iter().enumerate() {
            for index in [0, 1, 20, 99_999, 2_147_483_647] {
                let expected = descriptor.at_derivation_index(index).unwrap();
                let witness = accepted(wallet.witness_script(&Secp256k1, branch != 0, index));
                assert_eq!(
                    witness.bytes(),
                    expected.explicit_script().unwrap().as_bytes()
                );
                assert_eq!(
                    witness.program().as_slice(),
                    expected.script_pubkey().as_bytes()
                );
                if branch == 0 {
                    let text = accepted(wallet.receiving_address(&Secp256k1, index));
                    assert_eq!(
                        text.as_bytes(),
                        expected
                            .address(bitcoin::Network::Testnet)
                            .unwrap()
                            .to_string()
                            .as_bytes()
                    );
                }
            }
        }
        let mut wrong = keys.clone();
        wrong[0].chain_code = [99; 32].into();
        let bad = checksummed(&descriptor_body(&wrong, &fprs, required, account));
        assert!(
            WalletSession::new(&Secp256k1, &master, bad.as_bytes()).err()
                == Some(Refusal::KeyMismatch)
        );
        let mut wrong_key = keys.clone();
        wrong_key[0].public_key = Xpub::from_priv(
            &Context::new(),
            &Xpriv::new_master(NetworkKind::Test, &[0x91; 32]).unwrap(),
        )
        .public_key;
        let bad = checksummed(&descriptor_body(&wrong_key, &fprs, required, account));
        assert!(
            WalletSession::new(&Secp256k1, &master, bad.as_bytes()).err()
                == Some(Refusal::KeyMismatch)
        );
        let bad = checksummed(&descriptor_body(&keys, &fprs, required, account + 1));
        assert!(
            WalletSession::new(&Secp256k1, &master, bad.as_bytes()).err()
                == Some(Refusal::KeyMismatch)
        );
    }
}
