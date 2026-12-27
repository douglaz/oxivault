//! Which scripts are the wallet's own.
//!
//! A field of the file claims it, by naming a key and its path. The claim counts only if the wallet has
//! this key at this path, and the script is the one that this key makes.

use crate::derive::{KeyPath, Master, HARDENED};
use crate::hash::hash160;
use crate::psbt::{read_pair, Pair};
use crate::wire::Reader;
use crate::Refusal;

// Types of the fields that claim something, in the inputs' maps and in the outputs' maps.
pub(crate) const INPUT_KEY: u64 = 0x06;
pub(crate) const OUTPUT_KEY: u64 = 0x02;

/// A public key of the wallet and its path.
#[derive(Clone, Copy)]
pub struct WalletKey {
    pub path: KeyPath,
    /// The key in its compressed form.
    pub public_key: [u8; 33],
}

impl WalletKey {
    /// What to fill memory with that is lent to [`Review::new`](crate::Review::new). It is no key.
    pub const EMPTY: Self = WalletKey {
        path: KeyPath {
            taproot: false,
            account: 0,
            change: false,
            index: 0,
        },
        public_key: [0; 33],
    };
}

/// What a review has to know about the wallet.
#[derive(Clone, Copy)]
pub(crate) struct Wallet<'a> {
    pub(crate) master: &'a Master,
    /// The fingerprint of the master key (BIP-32). It marks the claims that are about this wallet.
    pub(crate) fingerprint: [u8; 4],
    /// The keys at the paths that the file claims, which the core has derived.
    pub(crate) keys: &'a [WalletKey],
}

/// The key that `script` belongs to, or nothing if no field of type `kind` in the map claims it for
/// this wallet. One false claim refuses the file.
pub(crate) fn owner(
    map: &[u8],
    kind: u64,
    script: &[u8],
    wallet: Wallet<'_>,
) -> Result<Option<WalletKey>, Refusal> {
    match find_claim(map, kind, wallet.fingerprint)? {
        None => Ok(None),
        Some(claim) => {
            let path = read_path(claim.value)?;
            let key = own_key(wallet.keys, path, claim.data)?;
            if script != pay_to(&key.public_key).as_slice() {
                return Err(Refusal::ScriptMismatch);
            }
            Ok(Some(key))
        }
    }
}

/// The path that the map claims for this wallet, if any.
pub(crate) fn claimed_path(
    map: &[u8],
    kind: u64,
    fingerprint: [u8; 4],
) -> Result<Option<KeyPath>, Refusal> {
    match find_claim(map, kind, fingerprint)? {
        None => Ok(None),
        Some(claim) => Ok(Some(read_path(claim.value)?)),
    }
}

/// The P2WPKH script of a public key (BIP-141).
fn pay_to(public_key: &[u8]) -> [u8; 22] {
    let mut script = [0; 22];
    script[1] = 20;
    script[2..].copy_from_slice(&hash160(public_key));
    script
}

/// The one claim for this wallet in a map. A script has one key, so two claims refuse the file.
fn find_claim(map: &[u8], kind: u64, fingerprint: [u8; 4]) -> Result<Option<Pair<'_>>, Refusal> {
    let mut reader = Reader::new(map);
    match next_claim(&mut reader, kind, fingerprint)? {
        None => Ok(None),
        Some(claim) => {
            if next_claim(&mut reader, kind, fingerprint)?.is_some() {
                return Err(Refusal::TwoClaims);
            }
            Ok(Some(claim))
        }
    }
}

fn next_claim<'a>(
    reader: &mut Reader<'a>,
    kind: u64,
    fingerprint: [u8; 4],
) -> Result<Option<Pair<'a>>, Refusal> {
    while let Some(pair) = read_pair(reader)? {
        if pair.kind == kind && starts_with(pair.value, &fingerprint) {
            return Ok(Some(pair));
        }
    }
    Ok(None)
}

fn starts_with(value: &[u8], fingerprint: &[u8]) -> bool {
    value.len() >= 4 && &value[..4] == fingerprint
}

/// The path in a claim: numbers of four bytes after the fingerprint.
fn read_path(value: &[u8]) -> Result<KeyPath, Refusal> {
    let mut reader = Reader::new(value);
    reader.take(4)?;
    let purpose = reader.u32()?;
    let coin = reader.u32()?;
    let account = reader.u32()?;
    let branch = reader.u32()?;
    let index = reader.u32()?;
    reader.finish()?;
    if purpose != HARDENED + 84
        || coin != HARDENED + 1
        || account < HARDENED
        || branch > 1
        || index >= HARDENED
    {
        return Err(Refusal::UnexpectedPath);
    }
    Ok(KeyPath {
        taproot: false,
        account: account - HARDENED,
        change: branch == 1,
        index,
    })
}

/// The wallet's key at this path, if it is the one that the file names.
fn own_key(known: &[WalletKey], path: KeyPath, public_key: &[u8]) -> Result<WalletKey, Refusal> {
    for key in known {
        if key.path == path && key.public_key.as_slice() == public_key {
            return Ok(*key);
        }
    }
    Err(Refusal::KeyMismatch)
}
