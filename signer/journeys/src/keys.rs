//! What is secret about the test words, from crates that share nothing with the signer.

use crate::common::WORDS;
use bitcoin::bip32::{DerivationPath, Xpriv};
use bitcoin::secp256k1::Secp256k1;
use bitcoin::NetworkKind;
use std::str::FromStr;

/// The seed, and the private keys and chain codes on the way to the addresses of
/// [`payment`](crate::common::payment).
pub fn all() -> Vec<(&'static str, Vec<u8>)> {
    let words = bip39::Mnemonic::parse(WORDS).expect("the words");
    let seed = words.to_seed("TREZOR");
    let secp = Secp256k1::new();
    let master = Xpriv::new_master(NetworkKind::Test, &seed).expect("a master key");
    let mut all = vec![("the seed", seed.to_vec())];
    for path in [
        "m",
        "m/84'",
        "m/84'/1'",
        "m/84'/1'/0'",
        "m/84'/1'/0'/0",
        "m/84'/1'/0'/1",
        "m/84'/1'/0'/0/3",
        "m/84'/1'/0'/1/1",
        "m/84'/1'/0'/1/4",
    ] {
        let path = DerivationPath::from_str(path).expect("a path");
        let key = master.derive_priv(&secp, &path).expect("a key");
        all.push(("a private key", key.private_key.secret_bytes().to_vec()));
        all.push(("a chain code", key.chain_code.as_bytes().to_vec()));
    }
    all
}
