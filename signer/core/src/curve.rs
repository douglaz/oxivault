/// The operations on secp256k1 that the wallet needs. The caller brings them, and the proofs are about
/// every implementation that keeps the laws in `../proofs/OxivaultSigner/Meaning/Curve.lean`.
///
/// Private keys, tweaks and digests are numbers of 32 bytes, highest first. A public key is a point in
/// its compressed form (SEC 1, section 2.3.3).
pub trait Curve {
    /// The public key of `secret`. Nothing if `secret` is 0, or not below the order of the curve.
    fn public_key(&self, secret: &[u8; 32]) -> Option<[u8; 33]>;

    /// `secret + tweak`, modulo the order of the curve. Nothing if `tweak` is not below the order, or
    /// if the sum is 0.
    fn add(&self, secret: &[u8; 32], tweak: &[u8; 32]) -> Option<[u8; 32]>;

    /// The compressed point `key + tweak*G`, accepting zero as a tweak. Nothing if the encoding
    /// is invalid, the tweak is outside the scalar range, or the sum is the point at infinity.
    fn tweak_public(&self, key: &[u8; 33], tweak: &[u8; 32]) -> Option<[u8; 33]>;

    /// For a valid secret d, return the secret n - d of the opposite point.
    fn negate(&self, secret: &[u8; 32]) -> Option<[u8; 32]>;

    /// An ECDSA signature: r and s, in 32 bytes each. The core does not trust it before `verify` has
    /// accepted it.
    fn sign(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]>;

    /// Whether `signature` is one of `digest` by the owner of `public_key`, and has the lower of the two
    /// possible values of s (BIP-146).
    fn verify(&self, public_key: &[u8; 33], digest: &[u8; 32], signature: &[u8; 64]) -> bool;

    /// BIP-340, Default Signing, with 32 zero auxiliary bytes.
    fn sign_schnorr(&self, secret: &[u8; 32], digest: &[u8; 32]) -> Option<[u8; 64]>;

    /// BIP-340, Verification, using the x-only output key.
    fn verify_schnorr(&self, key: &[u8], digest: &[u8; 32], signature: &[u8; 64]) -> bool;
}
