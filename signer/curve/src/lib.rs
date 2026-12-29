//! The curve operations of the signing core. `libsecp256k1` makes keys and signatures, and HACL*'s
//! operations check them independently.
//!
//! That this crate keeps the laws is not proven. The proofs assume the laws in
//! `../proofs/OxivaultSigner/Meaning/Curve.lean`, and `../compare/tests/curve.rs` tests them on this
//! implementation.
#![no_std]
#![deny(unsafe_code)]

mod hacl;
#[cfg(test)]
mod vectors;

use oxivault_signer_core::{Curve, Verifier};
use secp256k1::ecdsa::Signature;
use secp256k1::{Message, PublicKey, Scalar, SecretKey};

/// The library keeps its working memory in a static variable, so there is nothing to hold here.
#[derive(Clone, Copy, Default)]
pub struct Secp256k1;

impl Secp256k1 {
    /// Hides the numbers of all later calculations behind random ones, from somebody who measures the
    /// power or the radio waves. No result depends on it.
    pub fn blind(&self, noise: &[u8; 32]) {
        secp256k1::rerandomize_global_context(noise);
    }
}

impl Curve for Secp256k1 {
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]> {
        let key = SecretKey::from_secret_bytes(*secret).ok()?;
        Some(key.public_key().serialize())
    }

    fn add(&self, secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        // The tweak is secret. `Scalar::from_be_bytes` compares it in a time that depends on it, and
        // the check of a private key does not. That check refuses 0, which is a tweak like any other.
        let tweak = match SecretKey::from_secret_bytes(*tweak) {
            Ok(number) => Scalar::from(number),
            Err(_) if *tweak == [0; 32] => Scalar::ZERO,
            Err(_) => return None,
        };
        let key = SecretKey::from_secret_bytes(*secret).ok()?;
        Some(key.add_tweak(&tweak).ok()?.to_secret_bytes())
    }

    fn tweak_public(&self, key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]> {
        let key = PublicKey::from_byte_array_compressed(*key).ok()?;
        let tweak = Scalar::from_be_bytes(*tweak).ok()?;
        Some(key.add_exp_tweak(&tweak).ok()?.serialize())
    }

    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]> {
        let key = SecretKey::from_secret_bytes(*secret).ok()?;
        Some(key.negate().to_secret_bytes())
    }

    /// With the nonce of RFC 6979 and a low S.
    fn sign(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        let key = SecretKey::from_secret_bytes(*secret).ok()?;
        let signature = key.sign_ecdsa(Message::from_digest(*digest));
        Some(signature.serialize_compact())
    }

    fn verify(&self, public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        hacl::verify(public_key, digest, signature)
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        let pair = secp256k1::Keypair::from_secret_bytes(*secret).ok()?;
        Some(secp256k1::schnorr::sign_with_aux_rand(digest, &pair, &[0; 32]).to_byte_array())
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        let Ok(key) = <&[u8; 32]>::try_from(key) else {
            return false;
        };
        let mut bytes = [0; 96];
        bytes[..32].copy_from_slice(&signature[..32]);
        bytes[32..64].copy_from_slice(key);
        bytes[64..].copy_from_slice(digest);
        let challenge = oxivault_signer_core::tagged_hash(b"BIP0340/challenge", &bytes);
        hacl::schnorr(key, &challenge, signature)
    }
}

/// The same operations, and before each of them a call. Firmware shows its watchdog so that it gets on.
pub struct Telling<F>(pub F);

impl<F: Fn()> Curve for Telling<F> {
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]> {
        self.0();
        Secp256k1.public_key(secret)
    }
    fn add(&self, secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]> {
        self.0();
        Secp256k1.add(secret, tweak)
    }
    fn tweak_public(&self, key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]> {
        self.0();
        Secp256k1.tweak_public(key, tweak)
    }
    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]> {
        self.0();
        Secp256k1.negate(secret)
    }
    fn sign(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        self.0();
        Secp256k1.sign(secret, digest)
    }
    fn verify(&self, public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        self.0();
        Curve::verify(&Secp256k1, public_key, digest, signature)
    }
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]> {
        self.0();
        Secp256k1.sign_schnorr(secret, digest)
    }
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        self.0();
        Secp256k1.verify_schnorr(key, digest, signature)
    }
}

/// For firmware, by `libsecp256k1`: a function of HACL* would need 4.5 KB of the stack at once, and the
/// updater keeps every one below 4 KB.
impl Verifier for Secp256k1 {
    fn verify(&self, key: &[u8; 64], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
        let mut point = [4; 65];
        point[1..].copy_from_slice(key);
        let (Ok(key), Ok(mut signature)) = (
            PublicKey::from_byte_array_uncompressed(point),
            Signature::from_compact(signature),
        ) else {
            return false;
        };
        // The library wants a low S. With the other S, the same number was signed.
        signature.normalize_s();
        key.verify(Message::from_digest(*digest), &signature)
            .is_ok()
    }
}
