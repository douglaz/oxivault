extern crate std;
use super::*;
use std::vec::Vec;

fn bytes(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn official_schnorr() {
    let mut count = 0;
    for line in include_str!("../../compare/data/bip340.csv")
        .lines()
        .skip(1)
    {
        let v: Vec<_> = line.split(',').collect();
        let key: [u8; 32] = bytes(v[2]).try_into().unwrap();
        let msg = bytes(v[4]);
        let sig: [u8; 64] = bytes(v[5]).try_into().unwrap();
        let expected = v[6] == "TRUE";
        // The last four messages are outside the signer's 32-byte interface.
        let data = [&sig[..32], &key, &msg].concat();
        let hash = oxivault_signer_core::tagged_hash(b"BIP0340/challenge", &data);
        assert_eq!(
            hacl::schnorr(&key, &hash, &sig),
            expected,
            "vector {}",
            v[0]
        );
        if let Ok(digest) = <&[u8; 32]>::try_from(msg.as_slice()) {
            assert_eq!(Secp256k1.verify_schnorr(&key, digest, &sig), expected);
        }
        if !v[1].is_empty() {
            let secret = bytes(v[1]).try_into().unwrap();
            let aux = bytes(v[3]).try_into().unwrap();
            let pair = secp256k1::Keypair::from_secret_bytes(secret).unwrap();
            let signed = secp256k1::schnorr::sign_with_aux_rand(&msg, &pair, &aux);
            assert_eq!(signed.to_byte_array(), sig);
            if aux == [0; 32] && msg.len() == 32 {
                assert_eq!(
                    Secp256k1.sign_schnorr(&secret, msg.as_slice().try_into().unwrap()),
                    Some(sig)
                );
            }
        }
        count += 1;
    }
    assert_eq!(count, 19);
    std::println!("official schnorr: {{checked: {count}}}");
}

/// BIP-322 basic-test-vectors.json and generated-test-vectors.json.
/// Each public key and compact r || s comes from a simple P2WPKH witness.
#[test]
fn official_message() {
    use oxivault_signer_core::{message_digest, WalletKey};
    let key = WalletKey {
        public_key: bytes("02c7f12003196442943d8588e01aee840423cc54fc1521526a3b85c2b0cbd58872")
            .try_into()
            .unwrap(),
        ..WalletKey::EMPTY
    };
    let signature = bytes(
        "6517c8637a7bfc3a154edcba6196d64bbd5b73955cb7da7d1626bcdde466c364\
         22bf10d19fc0bb69b4596e306b362acaa835293cf693bb176f7324b531f5afec",
    );
    let (mut id, digest) = message_digest(b"Hello World", &key);
    id.reverse();
    assert_eq!(
        id.as_slice(),
        bytes("b79d196740ad5217771c1098fc4a4b51e0535c32236c71f1ea4d61a2d603352b")
    );
    let generated = WalletKey {
        public_key: bytes("02acb0623d96e381cc0b1bfeadcc68af226350d9df600e409b094ace3720a2283a")
            .try_into()
            .unwrap(),
        ..WalletKey::EMPTY
    };
    let (_, other) = message_digest(b"DWKEDKK2C5SCLJB46FD4N5XVIH", &generated);
    let second = bytes(
        "ba9d17a9c9aec45881463851e319fc895f1408f42b8dc733d0d2281c18ac2646\
         7ba046e7e8c43ccd1ad364e92fd24d9d9c1a1f3c2b0cf61be95e21cc4ec69fdc",
    );
    for (owner, digest, sig) in [(key, digest, signature), (generated, other, second)] {
        assert!(Curve::verify(
            &Secp256k1,
            &owner.public_key,
            &digest,
            &sig.try_into().unwrap()
        ));
    }
}
