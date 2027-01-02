//! Makes the signatures, and has each of them checked.

use crate::curve::Curve;
use crate::derive::{halves, zero_first};
use crate::digest::SpentHashes;
use crate::keys::Wallet;
use crate::psbt::Psbt;
use crate::review::{to_sign, ToSign};
use crate::signed::{Signature, LONGEST};
use crate::Refusal;

/// Writes one signature for each input to `space`, in their order. The verifier has accepted all of
/// them, or this refuses.
pub(crate) fn sign_all<C: Curve>(
    curve: &C,
    file: Psbt<'_>,
    wallet: Wallet<'_>,
    hashes: &SpentHashes,
    space: &mut [Signature],
) -> Result<(), Refusal> {
    for i in 0..file.transaction().input_count() {
        if i >= space.len() {
            return Err(Refusal::SignatureSpaceTooSmall);
        }
        space[i] = sign_one(curve, file, wallet, hashes, i)?;
    }
    Ok(())
}

/// The key is derived once more. A review holds public keys only.
fn sign_one<C: Curve>(
    curve: &C,
    file: Psbt<'_>,
    wallet: Wallet<'_>,
    hashes: &SpentHashes,
    i: usize,
) -> Result<Signature, Refusal> {
    let ToSign { key, digest } = to_sign(file, wallet, hashes, i)?;
    let private = wallet.master.key(curve, key.path)?;
    if key.path.taproot {
        let raw = checked_schnorr(curve, &private.secret, &key.tap_script, &digest)?;
        let mut stored = Signature::EMPTY;
        stored.encoded[..64].copy_from_slice(&raw);
        stored.length = 64;
        return Ok(stored);
    }
    let signature = private.sign(curve, &digest)?;
    if !curve.verify(&key.public_key, &digest, &signature) {
        return Err(Refusal::BadSignature);
    }
    Ok(encode(&signature))
}

/// BIP-86 uses the tweaked secret. Verify against the output key already
/// checked against the spent script, before returning any signature.
pub(crate) fn checked_schnorr<C: Curve>(
    curve: &C,
    secret: &[u8; 32],
    script: &[u8; 34],
    digest: &[u8; 32],
) -> Result<[u8; 64], Refusal> {
    let Some(tweaked) = crate::taproot::tweak_secret(curve, secret) else {
        return Err(Refusal::InvalidKey);
    };
    let Some(raw) = curve.sign_schnorr(&tweaked, digest) else {
        return Err(Refusal::InvalidKey);
    };
    if !curve.verify_schnorr(&script[2..], digest, &raw) {
        return Err(Refusal::BadSignature);
    }
    Ok(raw)
}

/// The signature in DER: a sequence of two integers, r and s (SEC 1, section C.8).
pub(crate) fn encode(signature: &[u8; 64]) -> Signature {
    let (r, s) = halves(signature);
    let mut der = [0; LONGEST];
    let middle = put_integer(&mut der, 2, &zero_first(&r));
    let end = put_integer(&mut der, middle, &zero_first(&s));
    der[0] = 0x30;
    der[1] = (end - 2) as u8;
    Signature {
        encoded: der,
        length: end,
    }
}

/// Writes one integer to `der` from position `at` on, and returns the position behind it. DER wants the
/// fewest bytes whose first bit is 0, because that bit is the sign.
fn put_integer(der: &mut [u8; LONGEST], at: usize, number: &[u8; 33]) -> usize {
    let start = needless(number);
    let end = at + 2 + (33 - start);
    der[at] = 0x02;
    der[at + 1] = (33 - start) as u8;
    der[at + 2..end].copy_from_slice(&number[start..]);
    end
}

/// How many zeros at the front can go.
fn needless(number: &[u8; 33]) -> usize {
    let mut i = 0;
    while i < 32 && number[i] == 0 && number[i + 1] < 0x80 {
        i += 1;
    }
    i
}
