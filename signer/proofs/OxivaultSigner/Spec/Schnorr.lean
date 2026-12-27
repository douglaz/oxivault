import OxivaultSigner.Spec.Taproot

/-! # BIP-340 signatures -/

namespace Spec.Schnorr

open Secp256k1

/-- BIP-340, Functions and Operations, lift_x. Specify the even root
by its equation and range rather than choosing a square root algorithm. -/
def Lift (pk : List UInt8) (x y : Field) : Prop :=
  pk.length = 32 ∧ x.val = ofBigEndian pk ∧ OnCurve x y ∧ y.val % 2 = 0

/-- BIP-340, Verification, e = int(hash_BIP0340/challenge(r || pk || m)) mod n. -/
def challenge (r pk message : List UInt8) : Nat :=
  ofBigEndian (Taproot.taggedHash ("BIP0340/challenge".toList.map fun c => UInt8.ofNat c.toNat)
    (r ++ pk ++ message)) % n

/-- BIP-340, Verification. The computed point R = sG − eP must be
finite, even and have x exactly equal to r. -/
def Signed (pk message signature : List UInt8) : Prop :=
  signature.length = 64 ∧ ∃ x y, Lift pk x y ∧
    let r := ofBigEndian (signature.take 32)
    let s := ofBigEndian (signature.drop 32)
    r < p ∧ s < n ∧
      let e := challenge (signature.take 32) pk message
      let neg := match mul e (.affine x y) with
        | .infinity => Point.infinity
        | .affine u v => .affine u (-v)
      match add (mul s G) neg with
      | .infinity => False
      | .affine rx ry => ry.val % 2 = 0 ∧ rx.val = r

end Spec.Schnorr
