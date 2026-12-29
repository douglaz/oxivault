import Mathlib.Data.ZMod.Basic
import OxivaultSigner.Spec.Bytes

/-!
# The curve secp256k1 and ECDSA

Transcriptions of SEC 1 (Elliptic Curve Cryptography, version 2.0) and SEC 2 (Recommended Elliptic
Curve Domain Parameters, version 2.0). Section numbers refer to them. All of this can be run, and
`Vectors.lean` runs it on official examples.
-/

namespace Spec.Secp256k1

/-! ## SEC 2, section 2.4.1: the parameters -/

def p : Nat := 2 ^ 256 - 2 ^ 32 - 2 ^ 9 - 2 ^ 8 - 2 ^ 7 - 2 ^ 6 - 2 ^ 4 - 1

/-- The order of the base point. -/
def n : Nat := 0xFFFFFFFF_FFFFFFFF_FFFFFFFF_FFFFFFFE_BAAEDCE6_AF48A03B_BFD25E8C_D0364141

instance : NeZero p := ⟨ by decide ⟩
instance : NeZero n := ⟨ by decide ⟩

/-- The numbers modulo p. -/
abbrev Field := ZMod p

/-- The curve is y^2 = x^3 + 7. -/
def OnCurve (x y : Field) : Prop := y ^ 2 = x ^ 3 + 7

/-- SEC 1, section 2.2.1: the points of the curve, and one more point O. -/
inductive Point where
  | infinity
  | affine (x y : Field)

/-- The base point. -/
def G : Point := .affine
  0x79BE667E_F9DCBBAC_55A06295_CE870B07_029BFCDB_2DCE28D9_59F2815B_16F81798
  0x483ADA77_26A3C465_5DA4FBFC_0E1108A8_FD17B448_A6855419_9C47D08F_FB10D4B8

/-! ## SEC 1, section 2.2.1: the group -/

/-- Rules 1 to 5 for the sum of two points. -/
def add : Point → Point → Point
  | .infinity, Q => Q
  | P, .infinity => P
  | .affine x1 y1, .affine x2 y2 =>
    if x1 = x2 then
      if y1 = y2 ∧ y1 ≠ 0 then
        let slope := 3 * x1 ^ 2 * (2 * y1)⁻¹
        let x3 := slope ^ 2 - 2 * x1
        .affine x3 (slope * (x1 - x3) - y1)
      else .infinity
    else
      let slope := (y2 - y1) * (x2 - x1)⁻¹
      let x3 := slope ^ 2 - x1 - x2
      .affine x3 (slope * (x1 - x3) - y1)

/-- `k` times a point: P + P + ... + P, by doubling. An even number 2j of P is j of P + P, and an odd
one has one P more. -/
def mul (k : Nat) (P : Point) : Point :=
  if k = 0 then .infinity
  else if k % 2 = 0 then mul (k / 2) (add P P)
  else add (mul (k / 2) (add P P)) P

/-- SEC 1, section 2.3.3: a point in its compressed form. The first byte says whether y is even. -/
def Point.compressed : Point → Option (List UInt8)
  | .infinity => none
  | .affine x y => some ((if y.val % 2 = 0 then 0x02 else 0x03) :: bigEndian 32 x.val)

/-- SEC 1, section 3.2.1: the public key of a private key, which is a number from 1 to n - 1. -/
def publicKey (d : Nat) : Option (List UInt8) :=
  if 1 ≤ d ∧ d < n then (mul d G).compressed else none

/-- SEC 1, section 2.3.4, and BIP-32's check that an imported point is on the curve.
The two square roots are opposites, because the field prime is 3 modulo 4. -/
def decompress : List UInt8 → Option Point
  | tag :: bytes => do
    let x := ofBigEndian bytes
    if bytes.length ≠ 32 ∨ (tag ≠ 2 ∧ tag ≠ 3) ∨ p ≤ x then none else
    let z := (x ^ 3 + 7) % p
    let r := Nat.powMod z ((p + 1) / 4) p
    let y := if r % 2 = tag.toNat % 2 then r else p - r
    if y ≥ p ∨ y % 2 ≠ tag.toNat % 2 ∨ y ^ 2 % p ≠ z then none else
      some (.affine x y)
  | [] => none

/-- BIP-32 public child derivation uses the serialized point `point(parse256(IL)) + Kpar`. -/
def tweakPublic (key : List UInt8) (tweak : Nat) : Option (List UInt8) := do
  if n ≤ tweak then none else
  let point ← decompress key
  (add point (mul tweak G)).compressed

/-! ## SEC 1, section 4.1.4: verifying an ECDSA signature -/

/-- The steps 1 to 8 for the point `Q`, a digest of 256 bits and the signature (r, s). -/
def Verifies (Q : Point) (digest : List UInt8) (r s : Nat) : Prop :=
  1 ≤ r ∧ r < n ∧ 1 ≤ s ∧ s < n ∧
    let e : ZMod n := ofBigEndian digest
    let u1 := e * (s : ZMod n)⁻¹
    let u2 := r * (s : ZMod n)⁻¹
    match add (mul u1.val G) (mul u2.val Q) with
    | .infinity => False
    | .affine x _ => x.val % n = r

/-- `signature` is r and s in 32 bytes each. It is a signature of `digest` by the owner of `publicKey`,
and s is the lower of its two possible values, as BIP-146 wants it. -/
def Signed (publicKey digest signature : List UInt8) : Prop :=
  let r := ofBigEndian (signature.take 32)
  let s := ofBigEndian (signature.drop 32)
  s ≤ n / 2 ∧ ∃ x y, OnCurve x y ∧ (Point.affine x y).compressed = some publicKey ∧
    Verifies (.affine x y) digest r s

end Spec.Secp256k1
