//! HACL*'s verifier (`../hacl`).
#![allow(unsafe_code)]

extern "C" {
    fn Hacl_K256_ECDSA_public_key_compressed_to_raw(raw: *mut u8, public_key: *const u8) -> bool;
    fn Hacl_K256_ECDSA_secp256k1_ecdsa_verify_hashed_msg(
        digest: *const u8,
        raw_public_key: *const u8,
        signature: *const u8,
    ) -> bool;
}

/// Whether this is a signature of the digest by the owner of the public key, with a low S.
pub fn verify(public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool {
    let mut raw = [0; 64];
    // SAFETY: the lengths are those that `Hacl_K256_ECDSA.h` states, in bytes: 64 and 33 for the first
    // function, and 32, 64 and 64 for the second. The functions keep no pointer. They write only to
    // `raw`, although their C types do not say so.
    unsafe {
        Hacl_K256_ECDSA_public_key_compressed_to_raw(raw.as_mut_ptr(), public_key.as_ptr())
            && Hacl_K256_ECDSA_secp256k1_ecdsa_verify_hashed_msg(
                digest.as_ptr(),
                raw.as_ptr(),
                signature.as_ptr(),
            )
    }
}
