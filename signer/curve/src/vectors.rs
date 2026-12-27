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
