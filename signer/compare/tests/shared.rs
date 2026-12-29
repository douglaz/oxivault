//! Descriptor encoding and public child derivation against independent libraries.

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
