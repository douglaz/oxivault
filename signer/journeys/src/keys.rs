//! What is secret about the test words, from crates that share nothing with the signer.

use crate::common::WORDS;
use bitcoin::bip32::{DerivationPath, Xpriv};
use bitcoin::key::TapTweak;
use bitcoin::secp256k1::Secp256k1;
use bitcoin::taproot::TapTweakHash;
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
        "m/86'",
        "m/86'/1'",
        "m/86'/1'/0'",
        "m/86'/1'/0'/0",
        "m/86'/1'/0'/1",
        "m/86'/1'/0'/0/0",
        "m/86'/1'/0'/1/4",
        "m/84'/1'/1'",
        "m/84'/1'/1'/0",
        "m/84'/1'/1'/0/0",
        "m/84'/1'/1'/0/1",
        "m/84'/1'/1'/0/2147483647",
        "m/86'/1'/1'",
        "m/86'/1'/1'/0",
        "m/86'/1'/1'/0/0",
        "m/86'/1'/1'/0/1",
        "m/86'/1'/1'/0/2147483647",
        "m/48'",
        "m/48'/1'",
        "m/48'/1'/0'",
        "m/48'/1'/0'/2'",
        "m/48'/1'/0'/2'/0",
        "m/48'/1'/0'/2'/0/0",
        "m/48'/1'/0'/2'/1",
        "m/48'/1'/0'/2'/1/0",
        "m/2147483647'",
    ] {
        let tap = path.starts_with("m/86'") && path.matches('/').count() == 5;
        let labels = if path == "m" {
            ("a private key", "a chain code")
        } else if path == "m/2147483647'" {
            ("the approval key", "the approval chain code")
        } else if path.starts_with("m/48'") {
            ("a shared private key", "a shared chain code")
        } else if path.contains("/1'/1'") {
            ("a receiving private key", "a receiving chain code")
        } else {
            ("a child private key", "a child chain code")
        };
        let path = DerivationPath::from_str(path).expect("a path");
        let key = master.derive_priv(&secp, &path).expect("a key");
        all.push((labels.0, key.private_key.secret_bytes().to_vec()));
        all.push((labels.1, key.chain_code.as_bytes().to_vec()));
        if tap {
            let pair = key.private_key.keypair(&secp);
            let (internal, _) = pair.x_only_public_key();
            let tweak = TapTweakHash::from_key_and_tweak(internal, None).to_scalar();
            let tweaked = pair.tap_tweak(&secp, None).to_keypair();
            all.push(("a Taproot tweak", tweak.to_be_bytes().to_vec()));
            all.push(("a tweaked key", tweaked.secret_bytes().to_vec()));
        }
    }
    all
}
