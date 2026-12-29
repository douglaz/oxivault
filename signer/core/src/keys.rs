//! Which scripts are the wallet's own.
//!
//! A field of the file claims it, by naming a key and its path. The claim counts only if the wallet has
//! this key at this path, and the script is the one that this key makes.

use crate::derive::{KeyPath, Master, HARDENED};
use crate::hash::hash160;
use crate::psbt::{find, read_pair, Pair};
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
    /// BIP-86 for Taproot and the version-0 script for a shared payment. Empty for P2WPKH.
    pub tap_script: [u8; 34],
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
        tap_script: [0; 34],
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
    check_fields(map, kind)?;
    match find_claim(map, kind, wallet.fingerprint)? {
        None => Ok(None),
        Some(claim) => {
            let path = read_path(claim.origin, claim.taproot)?;
            check_internal(map, kind, claim.taproot, claim.data)?;
            let key = own_key(wallet.keys, path, claim.data, script)?;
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
        Some(claim) => Ok(Some(read_path(claim.origin, claim.taproot)?)),
    }
}

/// The P2WPKH script of a public key (BIP-141).
pub(crate) fn pay_to(public_key: &[u8]) -> [u8; 22] {
    let mut script = [0; 22];
    script[1] = 20;
    script[2..].copy_from_slice(&hash160(public_key));
    script
}

pub(crate) struct Claim<'a> {
    pub(crate) taproot: bool,
    pub(crate) data: &'a [u8],
    pub(crate) origin: &'a [u8],
}

// BIP-371, Specification. PSBT_IN_TAP_BIP32_DERIVATION and PSBT_OUT_TAP_BIP32_DERIVATION.
fn tap_derivation(kind: u64) -> u64 {
    if kind == INPUT_KEY {
        0x16
    } else {
        0x07
    }
}

// Separate the leaf count from the origin. Only a single zero byte is allowed by the tree check.
fn as_claim(pair: Pair<'_>, kind: u64) -> Option<Claim<'_>> {
    if pair.kind == kind {
        return Some(Claim {
            taproot: false,
            data: pair.data,
            origin: pair.value,
        });
    }
    if pair.kind != tap_derivation(kind) {
        return None;
    }
    let origin = if pair.value.is_empty() {
        pair.value
    } else {
        &pair.value[1..]
    };
    Some(Claim {
        taproot: true,
        data: pair.data,
        origin,
    })
}

// BIP-371, Specification. A Taproot derivation starts with CompactSize(0).
// Reject script signatures, leaf scripts, Merkle roots and output trees, even on foreign maps.
fn key_only(pair: Pair<'_>, kind: u64) -> bool {
    if pair.kind == tap_derivation(kind) && (pair.value.is_empty() || pair.value[0] != 0) {
        return false;
    }
    if kind == INPUT_KEY {
        pair.kind != 0x14 && pair.kind != 0x15 && pair.kind != 0x18
    } else {
        pair.kind != 0x06
    }
}

fn check_fields(map: &[u8], kind: u64) -> Result<(), Refusal> {
    let mut reader = Reader::new(map);
    while let Some(pair) = read_pair(&mut reader)? {
        if !key_only(pair, kind) {
            return Err(Refusal::UnexpectedPath);
        }
    }
    Ok(())
}

// BIP-371, Specification. PSBT_IN_TAP_INTERNAL_KEY and PSBT_OUT_TAP_INTERNAL_KEY.
fn internal_key(kind: u64) -> u64 {
    if kind == INPUT_KEY {
        0x17
    } else {
        0x05
    }
}

fn check_internal(map: &[u8], kind: u64, taproot: bool, data: &[u8]) -> Result<(), Refusal> {
    match find(map, internal_key(kind))? {
        None if !taproot => Ok(()),
        Some(key) if taproot && key == data => Ok(()),
        _ => Err(Refusal::KeyMismatch),
    }
}

/// The one claim for this wallet in a map. A script has one key, so two claims refuse the file.
pub(crate) fn find_claim(
    map: &[u8],
    kind: u64,
    fingerprint: [u8; 4],
) -> Result<Option<Claim<'_>>, Refusal> {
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
) -> Result<Option<Claim<'a>>, Refusal> {
    while let Some(pair) = read_pair(reader)? {
        if let Some(claim) = as_claim(pair, kind) {
            if starts_with(claim.origin, &fingerprint) {
                return Ok(Some(claim));
            }
        }
    }
    Ok(None)
}

fn starts_with(value: &[u8], fingerprint: &[u8]) -> bool {
    value.len() >= 4 && &value[..4] == fingerprint
}

/// BIP-84 and BIP-86, Account derivation.
fn purpose_number(taproot: bool) -> u32 {
    if taproot {
        86
    } else {
        84
    }
}

/// The path in a claim: numbers of four bytes after the fingerprint.
fn read_path(value: &[u8], taproot: bool) -> Result<KeyPath, Refusal> {
    let mut reader = Reader::new(value);
    reader.take(4)?;
    let purpose = reader.u32()?;
    if purpose == HARDENED + 48 {
        return Err(Refusal::OpenSharedWallet);
    }
    let coin = reader.u32()?;
    let account = reader.u32()?;
    let branch = reader.u32()?;
    let index = reader.u32()?;
    reader.finish()?;
    if purpose != HARDENED + purpose_number(taproot)
        || coin != HARDENED + 1
        || account < HARDENED
        || branch > 1
        || index >= HARDENED
    {
        return Err(Refusal::UnexpectedPath);
    }
    Ok(KeyPath {
        taproot,
        account: account - HARDENED,
        change: branch == 1,
        index,
    })
}

fn same_origin(key: &WalletKey, public_key: &[u8]) -> bool {
    if key.path.taproot {
        &key.public_key[1..] == public_key
    } else {
        key.public_key.as_slice() == public_key
    }
}

fn same_script(key: &WalletKey, script: &[u8]) -> bool {
    if key.path.taproot {
        script == key.tap_script.as_slice()
    } else {
        script == pay_to(&key.public_key).as_slice()
    }
}

/// Both comparisons must succeed on the very same entry.
fn own_key(
    known: &[WalletKey],
    path: KeyPath,
    public_key: &[u8],
    script: &[u8],
) -> Result<WalletKey, Refusal> {
    let mut reason = Refusal::KeyMismatch;
    for key in known {
        if key.path == path && same_origin(key, public_key) {
            if same_script(key, script) {
                return Ok(*key);
            }
            reason = Refusal::ScriptMismatch;
        }
    }
    Err(reason)
}
