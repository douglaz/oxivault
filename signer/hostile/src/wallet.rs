//! The wallet that hostile files are about, in the core and in the `bitcoin` crate.

use bitcoin::bip32::{ChildNumber, Xpriv, Xpub};
use bitcoin::key::TapTweak;
use bitcoin::secp256k1::{All, Secp256k1, SecretKey};
use bitcoin::{CompressedPublicKey, Network, ScriptBuf, XOnlyPublicKey};
use oxivault_signer_core::{Curve, KeyPath, Master};
use oxivault_signer_curve as curve;
use std::collections::HashMap;
use std::hash::Hash;
use std::sync::{LazyLock, Mutex};

pub const WORDS: &str =
    "legal winner thank year wave sausage worth useful legal winner thank yellow";
/// The same words as a Standard SeedQR.
pub const WORDS_CODE: &[u8] = b"101920151790203919831533203119191019201517902040";
pub const PASSPHRASE: &str = "TREZOR";
pub const HARDENED: u32 = 1 << 31;

/// The signer's library, which remembers what it has said. Every file is signed twice, and all files are about
/// a few keys. The library itself is the business of [`curve`](crate::curve).
#[derive(Default)]
pub struct Remembers {
    public_keys: Known<[u8; 32], [u8; 33]>,
    children: Known<([u8; 33], [u8; 32]), [u8; 33]>,
    signatures: Known<(bool, [u8; 32], [u8; 32]), [u8; 64]>,
    verified: Known<Vec<u8>, ()>,
}

type Known<K, V> = Mutex<HashMap<K, Option<V>>>;

fn remember<K: Eq + Hash, V: Copy>(
    known: &Known<K, V>,
    key: K,
    new: impl FnOnce() -> Option<V>,
) -> Option<V> {
    let mut known = known.lock().unwrap();
    if known.len() > 10_000 {
        known.clear();
    }
    *known.entry(key).or_insert_with(new)
}

impl Curve for Remembers {
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]> {
        remember(&self.public_keys, *secret, || {
            curve::Secp256k1.public_key(secret)
        })
    }
    fn tweak_public(&self, key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]> {
        remember(&self.children, (*key, *tweak), || {
            curve::Secp256k1.tweak_public(key, tweak)
        })
    }
    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]> {
        curve::Secp256k1.negate(secret)
    }
    fn add(&self, secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        curve::Secp256k1.add(secret, tweak)
    }
    fn sign(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        remember(&self.signatures, (false, *secret, *digest), || {
            curve::Secp256k1.sign(secret, digest)
        })
    }
    fn verify(&self, public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        let good = || {
            curve::Secp256k1
                .verify(public_key, digest, signature)
                .then_some(())
        };
        remember(
            &self.verified,
            [&public_key[..], digest, signature].concat(),
            good,
        )
        .is_some()
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        let new = || curve::Secp256k1.sign_schnorr(secret, digest);
        remember(&self.signatures, (true, *secret, *digest), new)
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        let good = || {
            curve::Secp256k1
                .verify_schnorr(key, digest, signature)
                .then_some(())
        };
        remember(&self.verified, [key, digest, signature].concat(), good).is_some()
    }
}

/// One key of the wallet, as the `bitcoin` crate derives it.
#[derive(Clone, PartialEq)]
pub struct Key {
    pub path: KeyPath,
    pub secret: SecretKey,
    pub public: [u8; 33],
    pub script: ScriptBuf,
    /// The script with the keys of all signers, if the wallet is shared.
    pub witness: Option<ScriptBuf>,
}

impl Key {
    /// How a file names the key: with 33 bytes, or 32 for Taproot.
    pub fn name(&self) -> &[u8] {
        &self.public[self.path.taproot as usize..]
    }
}

pub struct Wallet {
    pub curve: Remembers,
    pub core: Master,
    pub library: Secp256k1<All>,
    pub fingerprint: [u8; 4],
    root: Xpriv,
    keys: Mutex<HashMap<[u32; 4], Key>>,
}

pub static WALLET: LazyLock<Wallet> = LazyLock::new(|| {
    let curve = Remembers::default();
    let core = Master::from_words(&curve, WORDS.as_bytes(), PASSPHRASE.as_bytes())
        .ok()
        .unwrap();
    let library = Secp256k1::new();
    let seed = bip39::Mnemonic::parse(WORDS).unwrap().to_seed(PASSPHRASE);
    let root = Xpriv::new_master(Network::Testnet, &seed).unwrap();
    Wallet {
        curve,
        core,
        fingerprint: root.fingerprint(&library).to_bytes(),
        library,
        root,
        keys: Mutex::default(),
    }
});

/// The numbers of a path, as files and BIP-32 write them.
pub fn numbers(path: KeyPath) -> [u32; 5] {
    let purpose = if path.taproot { 86 } else { 84 };
    let account = path.account.wrapping_add(HARDENED);
    [
        HARDENED + purpose,
        HARDENED + 1,
        account,
        path.change as u32,
        path.index,
    ]
}

/// The path that these numbers are, if it is one of the wallet's.
pub fn path(numbers: &[u32], taproot: bool) -> Option<KeyPath> {
    let &[_, _, account, branch, index] = numbers else {
        return None;
    };
    let path = KeyPath {
        taproot,
        account: account.checked_sub(HARDENED)?,
        change: branch == 1,
        index,
    };
    (self::numbers(path) == numbers && index < HARDENED).then_some(path)
}

impl Wallet {
    pub fn key(&self, path: KeyPath) -> Key {
        let mut known = self.keys.lock().unwrap();
        let short = [
            path.taproot as u32,
            path.account,
            path.change as u32,
            path.index,
        ];
        let new = || {
            let steps = numbers(path).map(ChildNumber::from);
            let secret = self.child(&steps).private_key;
            let public = secret.public_key(&self.library).serialize();
            let internal = XOnlyPublicKey::from_slice(&public[1..]).unwrap();
            let script = match path.taproot {
                true => ScriptBuf::new_p2tr_tweaked(internal.tap_tweak(&self.library, None).0),
                false => ScriptBuf::new_p2wpkh(
                    &CompressedPublicKey(secret.public_key(&self.library)).wpubkey_hash(),
                ),
            };
            Key {
                path,
                secret,
                public,
                script,
                witness: None,
            }
        };
        known.entry(short).or_insert_with(new).clone()
    }

    pub fn child(&self, steps: &[ChildNumber]) -> Xpriv {
        self.root.derive_priv(&self.library, &steps).unwrap()
    }

    /// The private key that all others come from.
    pub fn secret(&self) -> [u8; 32] {
        self.root.private_key.secret_bytes()
    }

    /// The public key of an account, as wallets write it. BIP-48 has a fourth step for the kind of script,
    /// and 2 is native SegWit.
    pub fn account(&self, purpose: u32, account: u32) -> String {
        let mut steps = vec![HARDENED + purpose, HARDENED + 1, HARDENED + account];
        if purpose == 48 {
            steps.push(HARDENED + 2);
        }
        let steps: Vec<_> = steps.into_iter().map(ChildNumber::from).collect();
        Xpub::from_priv(&self.library, &self.child(&steps)).to_string()
    }

    /// The fields that say that an input or output belongs to this key. `input` says which of both it is.
    pub fn claim(&self, input: bool, key: &Key) -> Vec<(Vec<u8>, Vec<u8>)> {
        let numbers = numbers(key.path).into_iter().flat_map(u32::to_le_bytes);
        let origin: Vec<u8> = self.fingerprint.into_iter().chain(numbers).collect();
        let named = |kind: u8| [&[kind], key.name()].concat();
        match (key.path.taproot, input) {
            (false, _) => vec![(named(if input { 6 } else { 2 }), origin)],
            (true, _) => {
                let (derivation, internal) = if input { (0x16, 0x17) } else { (7, 5) };
                vec![
                    (named(derivation), [&[0], &origin[..]].concat()),
                    (vec![internal], key.name().to_vec()),
                ]
            }
        }
    }
}
