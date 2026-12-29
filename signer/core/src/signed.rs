//! Writes the file back with signatures, which are made and checked before.
//!
//! This copies the file and adds one field at the end of each input's map.

// The translation has no model of `contains`.
#![allow(clippy::manual_range_contains)]

use crate::digest::SIGHASH_ALL;
use crate::keys::Wallet;
use crate::psbt::{fields, has_key, Psbt};
use crate::review::spent;
use crate::Refusal;

/// Key type of a signature in an input's map.
const PARTIAL_SIGNATURE: u8 = 0x02;

/// The length of a DER signature is between these two.
const SHORTEST: usize = 8;
pub(crate) const LONGEST: usize = 72;

/// A DER-encoded ECDSA signature or a 64-byte BIP-340 signature.
#[derive(Clone, Copy)]
pub struct Signature {
    /// The signature is at the front. What follows it does not matter.
    pub(crate) encoded: [u8; LONGEST],
    pub(crate) length: usize,
}

impl Signature {
    /// What to fill memory with that is lent to [`SigningRequest::sign`](crate::SigningRequest::sign).
    /// It is no signature.
    pub const EMPTY: Self = Signature {
        encoded: [0; LONGEST],
        length: 0,
    };
}

/// Writes the whole file to the front of `out`, and returns its length.
pub(crate) fn write(
    file: Psbt<'_>,
    wallet: Wallet<'_>,
    signatures: &[Signature],
    out: &mut [u8],
) -> Result<usize, Refusal> {
    if signatures.len() != file.transaction().input_count() {
        return Err(Refusal::SignatureCount);
    }
    let at = put(out, 0, file.head)?;
    let at = write_inputs(file, wallet, signatures, out, at)?;
    put(out, at, file.outputs)
}

fn write_inputs(
    file: Psbt<'_>,
    wallet: Wallet<'_>,
    signatures: &[Signature],
    out: &mut [u8],
    start: usize,
) -> Result<usize, Refusal> {
    let mut at = start;
    for i in 0..signatures.len() {
        at = write_input(file, wallet, i, signatures, out, at)?;
    }
    Ok(at)
}

/// Writes the map of the input at position `i`, with its signature as the last field.
fn write_input(
    file: Psbt<'_>,
    wallet: Wallet<'_>,
    i: usize,
    signatures: &[Signature],
    out: &mut [u8],
    start: usize,
) -> Result<usize, Refusal> {
    let length = signatures[i].length;
    if length < SHORTEST || length > LONGEST {
        return Err(Refusal::SignatureLength);
    }
    let key = spent(file, wallet, i)?.key;
    let map = file.input_map(i)?;
    let encoded = &signatures[i].encoded[..length];
    if key.path.taproot {
        // BIP-371 PSBT_IN_TAP_KEY_SIG. DEFAULT has no type byte.
        write_field(map, &[0x13], encoded, &[], out, start)
    } else {
        let field_key = signature_key(&key.public_key);
        write_field(map, &field_key, encoded, &[SIGHASH_ALL as u8], out, start)
    }
}

/// Each length here fits in one CompactSize byte. The type byte, when
/// present, belongs to the value. The last zero ends the input map.
pub(crate) fn write_field(
    map: &[u8],
    field_key: &[u8],
    encoded: &[u8],
    suffix: &[u8],
    out: &mut [u8],
    start: usize,
) -> Result<usize, Refusal> {
    if has_key(map, field_key)? {
        return Err(Refusal::AlreadySigned);
    }
    let at = put(out, start, fields(map)?)?;
    let at = put(out, at, &[field_key.len() as u8])?;
    let at = put(out, at, field_key)?;
    let at = put(out, at, &[(encoded.len() + suffix.len()) as u8])?;
    let at = put(out, at, encoded)?;
    let at = put(out, at, suffix)?;
    put(out, at, &[0])
}

/// The key of the field that holds the signature of `public_key`.
pub(crate) fn signature_key(public_key: &[u8]) -> [u8; 34] {
    let mut key = [PARTIAL_SIGNATURE; 34];
    key[1..].copy_from_slice(public_key);
    key
}

/// Writes `bytes` to `out` from position `at` on, and returns the position behind them.
pub(crate) fn put(out: &mut [u8], at: usize, bytes: &[u8]) -> Result<usize, Refusal> {
    if bytes.len() > out.len() - at {
        return Err(Refusal::OutputTooSmall);
    }
    let end = at + bytes.len();
    out[at..end].copy_from_slice(bytes);
    Ok(end)
}
