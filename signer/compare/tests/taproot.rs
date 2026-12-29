//! Key-only outputs against the wallet vectors and independent public derivation.

use bitcoin::bip32::Xpriv;
use bitcoin::hex::FromHex;
use bitcoin::secp256k1::{Secp256k1 as Library, SecretKey};
use bitcoin::{Address, CompressedPublicKey, Network};
use oxivault_signer_core::{address, tagged_hash, taproot_script, Curve};
use oxivault_signer_curve::Secp256k1;

mod common;

#[test]
fn official_outputs() {
    let v: serde_json::Value = serde_json::from_str(include_str!("../data/outputs.json")).unwrap();
    let w = &v["bip341"];
    let field = |name: &str| <[u8; 32]>::from_hex(w[name].as_str().unwrap()).unwrap();
    let secret = field("secret");
    assert_eq!(
        Secp256k1.public_key(&secret).unwrap()[1..],
        field("internal")
    );
    assert_eq!(tagged_hash(b"TapTweak", &field("internal")), field("tweak"));
    let expected = Vec::from_hex(w["script"].as_str().unwrap()).unwrap();
    assert_eq!(taproot_script(&Secp256k1, &secret).unwrap()[..], expected);
    assert_eq!(
        Secp256k1.public_key(&field("tweaked")).unwrap()[1..],
        expected[2..]
    );

    // BIP-86's published paths use coin type 0. Only the comparison derives these.
    let seed = bip39::Mnemonic::from_entropy(&[0; 16]).unwrap().to_seed("");
    let master = Xpriv::new_master(Network::Bitcoin, &seed).unwrap();
    for (i, path) in ["0/0", "0/1", "1/0"].iter().enumerate() {
        let path: bitcoin::bip32::DerivationPath = format!("m/86'/0'/0'/{path}").parse().unwrap();
        let key = master.derive_priv(&Library::new(), &path).unwrap();
        let script = taproot_script(&Secp256k1, &key.private_key.secret_bytes()).unwrap();
        assert_eq!(
            script[..],
            Vec::from_hex(v["bip86"][i].as_str().unwrap()).unwrap()
        );
        let published = bitcoin::ScriptBuf::from_bytes(script.to_vec());
        let expected = Address::from_script(&published, Network::Testnet).unwrap();
        assert_eq!(
            common::accepted(address(&script)).as_bytes(),
            expected.to_string().as_bytes()
        );
    }

    // BIP-84 sticks to coin type 0 as well. The same script has a different network prefix.
    let path: bitcoin::bip32::DerivationPath = "m/84'/0'/0'/0/0".parse().unwrap();
    let key = master.derive_priv(&Library::new(), &path).unwrap();
    let public = CompressedPublicKey(key.private_key.public_key(&Library::new()));
    let main = Address::p2wpkh(&public, Network::Bitcoin);
    assert_eq!(
        main.to_string(),
        "bc1qcr8te4kr609gcawutmrza0j4xv80jy8z306fyu"
    );
    let test = Address::p2wpkh(&public, Network::Testnet);
    assert_eq!(
        common::accepted(address(main.script_pubkey().as_bytes())).as_bytes(),
        test.to_string().as_bytes()
    );
}

#[test]
fn random_outputs() {
    let secp = Library::new();
    let mut random = common::Random(86);
    for _ in 0..500 {
        let d = random.bytes();
        let (internal, _) = SecretKey::from_slice(&d).unwrap().x_only_public_key(&secp);
        let expected = Address::p2tr(&secp, internal, None, Network::Testnet);
        let script = taproot_script(&Secp256k1, &d).unwrap();
        assert_eq!(script[..], *expected.script_pubkey().as_bytes());
        assert_eq!(
            common::accepted(address(&script)).as_bytes(),
            expected.to_string().as_bytes()
        );
        let negative = Secp256k1.negate(&d).unwrap();
        assert_eq!(taproot_script(&Secp256k1, &negative), Some(script));
    }
    assert_eq!(taproot_script(&Secp256k1, &[0; 32]), None);
    assert_eq!(taproot_script(&Secp256k1, &[255; 32]), None);
}
