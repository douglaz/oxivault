//! The hashes against the `bitcoin` crate, on random messages.

use bitcoin::hashes::{
    hash160, ripemd160, sha256, sha256d, sha512, Hash, HashEngine, Hmac, HmacEngine,
};
use oxivault_signer_core as core;

mod common;
use common::Random;

#[test]
fn random_hashes() {
    let mut random = Random(1);
    for case in 0..4_000 {
        let length = if case < 300 {
            case
        } else {
            random.below(5_000)
        };
        let message: Vec<u8> = (0..length).map(|_| random.next() as u8).collect();
        assert_eq!(
            core::sha256(&message),
            sha256::Hash::hash(&message).to_byte_array()
        );
        assert_eq!(
            core::ripemd160(&message),
            ripemd160::Hash::hash(&message).to_byte_array()
        );
        assert_eq!(
            core::hash256(&message),
            sha256d::Hash::hash(&message).to_byte_array()
        );
        assert_eq!(
            core::hash160(&message),
            hash160::Hash::hash(&message).to_byte_array()
        );
        assert_eq!(
            core::sha512(&message),
            sha512::Hash::hash(&message).to_byte_array()
        );
        let key = &message[..random.below(message.len() + 1).min(300)];
        let mut engine = HmacEngine::<sha512::Hash>::new(key);
        engine.input(&message);
        assert_eq!(
            core::hmac_sha512(key, &message),
            Hmac::from_engine(engine).to_byte_array()
        );
    }
}
