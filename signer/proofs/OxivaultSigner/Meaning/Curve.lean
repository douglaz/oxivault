import OxivaultSigner.Generated.Derive
import OxivaultSigner.Meaning.Bytes
import OxivaultSigner.Spec.Bip32
import OxivaultSigner.Spec.Wallet
import OxivaultSigner.Spec.Schnorr

/-!
# What is assumed about the curve library

The Rust core asks its caller for the operations on the curve. The theorems about keys and signatures
have these laws as a hypothesis, so they hold for every library that keeps them. They are not axioms.
-/

open Aeneas Aeneas.Std Result
open Spec.Secp256k1 (n publicKey Signed)

namespace Meaning

/-- The number that a private key, a tweak or a digest is, highest byte first. -/
def number {size : Usize} (b : Array U8 size) : Nat := Spec.ofBigEndian (bytes b.val)

/-- The laws. Each says that a call comes back, and what the answer then is. -/
structure CurveLaws {C : Type} (inst : core_rs.curve.Curve C) (curve : C) : Prop where
  /-- The public key of SEC 1, for every 32 bytes, and nothing if they are no private key. -/
  public_key : ∀ secret, inst.public_key curve secret ⦃ answer =>
    answer.map (fun key => bytes key.val) = publicKey (number secret) ⦄
  /-- The sum modulo n, if `secret` is a private key. Nothing if the tweak is too large or the sum
  is 0. -/
  add : ∀ secret tweak, 1 ≤ number secret → number secret < n →
    inst.add curve secret tweak ⦃ answer => answer.map number =
      if n ≤ number tweak ∨ (number tweak + number secret) % n = 0 then none
      else some ((number tweak + number secret) % n) ⦄
  /-- For every compressed-key encoding, including invalid ones, and every tweak. -/
  tweak_public : ∀ key tweak, inst.tweak_public curve key tweak ⦃ answer =>
    answer.map (fun key => bytes key.val) =
      Spec.Secp256k1.tweakPublic (bytes key.val) (number tweak) ⦄
  /-- Only used after the public key has established that d is valid. -/
  negate : ∀ secret, 1 ≤ number secret → number secret < n →
    inst.negate curve secret ⦃ answer => answer.map number = some (n - number secret) ⦄
  /-- Nothing is assumed about signatures. The core has each of them verified. -/
  sign : ∀ secret digest, inst.sign curve secret digest ⦃ _ => True ⦄
  /-- What is accepted is a signature of the digest by the owner of the key. That every signature is
  accepted is not assumed. -/
  verify : ∀ key digest signature, inst.verify curve key digest signature ⦃ accepted =>
    accepted = true → Signed (bytes key.val) (bytes digest.val) (bytes signature.val) ⦄

  /-- The signing library may fail or return arbitrary bytes. -/
  sign_schnorr : ∀ secret digest, inst.sign_schnorr curve secret digest ⦃ _ => True ⦄
  /-- Only soundness of an acceptance is required. -/
  verify_schnorr : ∀ key digest signature, inst.verify_schnorr curve key digest signature ⦃ accepted =>
    accepted = true → Spec.Schnorr.Signed (bytes key.val) (bytes digest.val) (bytes signature.val) ⦄

/-! ## Paths and keys -/

def path (p : core_rs.derive.KeyPath) : Spec.KeyPath :=
  { account := p.account.val, change := p.change, index := p.index.val, taproot := p.taproot }

def privateKey (key : core_rs.derive.PrivateKey) : Spec.Bip32.PrivateKey where
  k := number key.secret
  c := bytes key.chain_code.val

end Meaning
