//! The wallet's keys, from its seed words (BIP-32, BIP-84 and BIP-86).

use crate::curve::Curve;
use crate::hash::hash160;
use crate::hmac::{hmac_sha512, Hmac};
use crate::refusal::Refusal;
use crate::words::seed_from_words;

/// Path numbers from here on are hardened.
pub(crate) const HARDENED: u32 = 0x8000_0000;

/// The path `m/purpose'/1'/account'/change/index` of a key on the test networks.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct KeyPath {
    pub account: u32,
    /// Whether this is the branch for change. The other branch is for receiving.
    pub change: bool,
    pub index: u32,
    /// Purpose 86 for Taproot, 84 for P2WPKH.
    pub taproot: bool,
}

/// A private key with its chain code, which BIP-32 calls an extended private key.
#[derive(Clone, Copy)]
pub struct PrivateKey {
    pub(crate) secret: [u8; 32],
    chain_code: [u8; 32],
}

impl PrivateKey {
    /// The master key of a seed.
    pub fn master<C: Curve>(curve: &C, seed: &[u8]) -> Result<Self, Refusal> {
        let (secret, chain_code) = halves(&hmac_sha512(b"Bitcoin seed", seed));
        // This refuses a number that is no private key.
        public_key(curve, &secret)?;
        Ok(PrivateKey { secret, chain_code })
    }

    /// The child with this number. The numbers from 2^31 on are for hardened children.
    pub fn child<C: Curve>(&self, curve: &C, number: u32) -> Result<Self, Refusal> {
        let parent = if number >= HARDENED {
            zero_first(&self.secret)
        } else {
            public_key(curve, &self.secret)?
        };
        self.next(curve, &parent, number)
    }

    /// The rest of the derivation, which is the same for both kinds of children.
    fn next<C: Curve>(&self, curve: &C, parent: &[u8; 33], number: u32) -> Result<Self, Refusal> {
        let mut keyed = Hmac::new(&self.chain_code);
        keyed.update(parent);
        keyed.update(&number.to_be_bytes());
        let (tweak, chain_code) = halves(&keyed.finish());
        match curve.add(&self.secret, &tweak) {
            Some(secret) => Ok(PrivateKey { secret, chain_code }),
            None => Err(Refusal::InvalidKey),
        }
    }

    /// The public key in its compressed form.
    pub fn public_key<C: Curve>(&self, curve: &C) -> Result<[u8; 33], Refusal> {
        public_key(curve, &self.secret)
    }

    pub(crate) fn sign<C: Curve>(&self, curve: &C, digest: &[u8; 32]) -> Result<[u8; 64], Refusal> {
        match curve.sign(&self.secret, digest) {
            Some(signature) => Ok(signature),
            None => Err(Refusal::InvalidKey),
        }
    }

    pub fn chain_code(&self) -> [u8; 32] {
        self.chain_code
    }

    /// The first bytes of the hash of the public key.
    pub fn fingerprint<C: Curve>(&self, curve: &C) -> Result<[u8; 4], Refusal> {
        let hash = hash160(&self.public_key(curve)?);
        Ok([hash[0], hash[1], hash[2], hash[3]])
    }
}

/// The wallet of some seed words: its master key and the fingerprint of that key.
#[derive(Clone, Copy)]
pub struct Master {
    key: PrivateKey,
    fingerprint: [u8; 4],
}

impl Master {
    /// The words must have one space between them, as [`seed_from_words`] wants it.
    pub fn from_words<C: Curve>(
        curve: &C,
        sentence: &[u8],
        passphrase: &[u8],
    ) -> Result<Self, Refusal> {
        let key = PrivateKey::master(curve, &seed_from_words(sentence, passphrase)?)?;
        let fingerprint = key.fingerprint(curve)?;
        Ok(Master { key, fingerprint })
    }

    pub fn fingerprint(&self) -> [u8; 4] {
        self.fingerprint
    }

    /// Whether both are the same wallet. It compares the keys, as two wallets can have one fingerprint.
    pub fn same(&self, other: &Self) -> bool {
        self.key.secret == other.key.secret && self.key.chain_code == other.key.chain_code
    }

    /// The key `m/purpose'/1'`, for the chosen purpose.
    pub fn coin<C: Curve>(&self, curve: &C, taproot: bool) -> Result<PrivateKey, Refusal> {
        let purpose = if taproot { 86 } else { 84 };
        self.key
            .child(curve, HARDENED + purpose)?
            .child(curve, HARDENED + 1)
    }

    /// The key `m/purpose'/1'/account'`, from which all keys of an account come.
    pub fn account<C: Curve>(
        &self,
        curve: &C,
        taproot: bool,
        account: u32,
    ) -> Result<PrivateKey, Refusal> {
        if account >= HARDENED {
            return Err(Refusal::UnexpectedPath);
        }
        self.coin(curve, taproot)?.child(curve, HARDENED + account)
    }

    /// The BIP-48 native SegWit multisig account at `m/48'/1'/account'/2'`.
    pub(crate) fn shared_account<C: Curve>(
        &self,
        curve: &C,
        account: u32,
    ) -> Result<PrivateKey, Refusal> {
        if account >= HARDENED {
            return Err(Refusal::UnexpectedPath);
        }
        self.key
            .child(curve, HARDENED + 48)?
            .child(curve, HARDENED + 1)?
            .child(curve, HARDENED + account)?
            .child(curve, HARDENED + 2)
    }

    /// BIP-32 serialization of the BIP-48 native SegWit testnet account's public key.
    pub fn shared_public_key<C: Curve>(
        &self,
        curve: &C,
        account: u32,
    ) -> Result<[u8; 78], Refusal> {
        if account >= HARDENED {
            return Err(Refusal::UnexpectedPath);
        }
        let parent = self
            .key
            .child(curve, HARDENED + 48)?
            .child(curve, HARDENED + 1)?
            .child(curve, HARDENED + account)?;
        let key = parent.child(curve, HARDENED + 2)?;
        let mut bytes = [0; 78];
        bytes[..5].copy_from_slice(&[0x04, 0x35, 0x87, 0xcf, 4]);
        bytes[5..9].copy_from_slice(&parent.fingerprint(curve)?);
        bytes[9..13].copy_from_slice(&(HARDENED + 2).to_be_bytes());
        bytes[13..45].copy_from_slice(&key.chain_code());
        bytes[45..].copy_from_slice(&key.public_key(curve)?);
        Ok(bytes)
    }

    /// The key at a path.
    pub fn key<C: Curve>(&self, curve: &C, path: KeyPath) -> Result<PrivateKey, Refusal> {
        if path.index >= HARDENED {
            return Err(Refusal::UnexpectedPath);
        }
        self.account(curve, path.taproot, path.account)?
            .child(curve, path.change as u32)?
            .child(curve, path.index)
    }

    /// The dedicated hardened child at `m/2147483647'`, used only for wallet approval.
    pub(crate) fn approval_key<C: Curve>(&self, curve: &C) -> Result<[u8; 32], Refusal> {
        Ok(self.key.child(curve, 0xffff_ffff)?.secret)
    }
}

fn public_key<C: Curve>(curve: &C, secret: &[u8; 32]) -> Result<[u8; 33], Refusal> {
    match curve.public_key(secret) {
        Some(key) => Ok(key),
        None => Err(Refusal::InvalidKey),
    }
}

/// A private key in the length of a public key.
pub(crate) fn zero_first(secret: &[u8; 32]) -> [u8; 33] {
    let mut bytes = [0; 33];
    bytes[1..].copy_from_slice(secret);
    bytes
}

pub(crate) fn halves(bytes: &[u8; 64]) -> ([u8; 32], [u8; 32]) {
    let (mut left, mut right) = ([0; 32], [0; 32]);
    left.copy_from_slice(&bytes[..32]);
    right.copy_from_slice(&bytes[32..]);
    (left, right)
}
