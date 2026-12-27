import OxivaultSigner.Spec.Secp256k1
import OxivaultSigner.Spec.Sha256

/-! # Single-key Taproot outputs without a script tree -/

namespace Spec.Taproot

open Secp256k1 (n publicKey)

/-- BIP-340, “Tagged Hashes”. Both copies of the tag digest precede the message. -/
def taggedHash (tag message : List UInt8) : List UInt8 :=
  let h := sha256 tag
  sha256 (h ++ h ++ message)

/-- BIP-341, “Computing the output script”, with the empty byte string for h.
BIP-340 serializes a point by dropping the parity byte of its compressed encoding. -/
def tweak (P : List UInt8) : Nat :=
  ofBigEndian (taggedHash ("TapTweak".toList.map fun c => UInt8.ofNat c.toNat) (P.drop 1))

/-- BIP-341, “Computing the output script”, taproot_tweak_seckey. The prefix 02
means even y (SEC 1 §2.3.3). A zero result cannot be a signing key. -/
def tweakSecret (d : Nat) : Option Nat := do
  let P ← publicKey d
  let secret := if P.head? = some 2 then d else n - d
  let t := tweak P
  let q := (t + secret) % n
  if n ≤ t ∨ q = 0 then none else some q

/-- BIP-86, “Address derivation”, via BIP-341's private derivation of Q.
BIP-340, “Public Key Generation”, discards the parity of Q as well. -/
def outputKey (d : Nat) : Option (List UInt8) := do
  let q ← tweakSecret d
  let Q ← publicKey q
  pure (Q.drop 1)

/-- BIP-86, “Address derivation”. OP_1 followed by a push of 32 bytes. -/
def script (d : Nat) : Option (List UInt8) :=
  (outputKey d).map fun x => [0x51, 0x20] ++ x

end Spec.Taproot
