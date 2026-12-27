//! Single-key Taproot outputs without a script tree (BIP-86).

// The translation supports explicit Option matches. Its rule for ? is for Result.
#![allow(clippy::question_mark)]

use crate::hash::{sha256, Hasher};
use crate::sha256::Sha256;
use crate::Curve;

/// BIP-340, Tagged Hashes. Two copies of the tag digest fill the first block.
pub fn tagged_hash(tag: &[u8], message: &[u8]) -> [u8; 32] {
    let prefix = sha256(tag);
    let mut state = Hasher::new(Sha256::new());
    state.update(&prefix);
    state.update(&prefix);
    state.update(message);
    state.finish()
}

/// BIP-341, Computing the output script, taproot_tweak_seckey with an empty h.
/// The parity is public. Only the x coordinate goes into the hash.
pub(crate) fn tweak_secret<C: Curve>(curve: &C, secret: &[u8; 32]) -> Option<[u8; 32]> {
    let Some(public) = curve.public_key(secret) else {
        return None;
    };
    let even = if public[0] == 2 {
        *secret
    } else {
        let Some(opposite) = curve.negate(secret) else {
            return None;
        };
        opposite
    };
    let tweak = tagged_hash(b"TapTweak", &public[1..]);
    curve.add(&even, &tweak)
}

/// BIP-86, Address derivation. The output key is x(Q) for the tweaked secret.
pub fn taproot_script<C: Curve>(curve: &C, secret: &[u8; 32]) -> Option<[u8; 34]> {
    let Some(tweaked) = tweak_secret(curve, secret) else {
        return None;
    };
    let Some(output) = curve.public_key(&tweaked) else {
        return None;
    };
    Some(pay_to(&output))
}

fn pay_to(output: &[u8; 33]) -> [u8; 34] {
    let mut script = [0; 34];
    script[0] = 0x51;
    script[1] = 32;
    script[2..].copy_from_slice(&output[1..]);
    script
}
