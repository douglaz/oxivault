import OxivaultSigner.Proofs.Derive

/-!
# The laws of the curve can hold

The laws in `Meaning/Curve.lean` do not contradict each other: here is a library that keeps them all.
It is the specification itself, so it cannot be run. It signs whenever there is a signature, and its
verifier accepts every signature that `Spec.Secp256k1.Signed` allows. So the theorems about signed files
are not empty for it. `Run.lean` has a library that can be run, and signs a file with it.
-/

open Aeneas Aeneas.Std Result
open Spec.Secp256k1 (n publicKey Signed)

namespace Proofs.Laws

/-- A number that fits comes back from its bytes. -/
theorem of_littleEndian (count m : Nat) (h : m < 256 ^ count) :
    Spec.ofLittleEndian (Spec.littleEndian count m) = m := by
  induction count generalizing m with
  | zero => simp at h; simp [h, Spec.littleEndian, Spec.ofLittleEndian]
  | succ count ih =>
    have := ih (m / 256) (by rw [pow_succ] at h; omega)
    rw [Spec.littleEndian, Spec.ofLittleEndian, this]
    simp
    omega

theorem of_bigEndian (count m : Nat) (h : m < 256 ^ count) :
    Spec.ofBigEndian (Spec.bigEndian count m) = m := by
  rw [Spec.ofBigEndian, Spec.bigEndian, List.reverse_reverse, of_littleEndian count m h]

/-- A list of bytes as a Rust array. -/
def array (size : Usize) (l : List UInt8) (h : l.length = size.val) : Array U8 size :=
  Array.make size (l.map fun b => ⟨ b.toBitVec ⟩) (by simpa using h)

theorem bytes_array (size : Usize) (l : List UInt8) (h : l.length = size.val) :
    Meaning.bytes (array size l h).val = l := by
  simp only [array, Array.make_val, Meaning.bytes, List.map_map]
  exact List.map_id'' (fun _ => rfl) l

/-- A list of bytes as an answer of the library, if it has the right length. -/
def answer (size : Usize) (l : Option (List UInt8)) : Option (Array U8 size) :=
  l.bind fun l => if h : l.length = size.val then some (array size l h) else none

theorem answer_bytes (size : Usize) (l : Option (List UInt8))
    (h : ∀ l', l = some l' → l'.length = size.val) :
    (answer size l).map (fun a => Meaning.bytes a.val) = l := by
  cases l with
  | none => rfl
  | some l => simp [answer, h l rfl, bytes_array]

theorem publicKey_length (d : Nat) (K : List UInt8) (h : publicKey d = some K) : K.length = 33 := by
  unfold publicKey at h
  split at h
  · unfold Spec.Secp256k1.Point.compressed at h
    split at h
    · simp at h
    · obtain rfl := Option.some.inj h
      simp
  · simp at h

theorem tweakPublic_length (key : List UInt8) (t : Nat) (out : List UInt8)
    (h : Spec.Secp256k1.tweakPublic key t = some out) : out.length = 33 := by
  simp only [Spec.Secp256k1.tweakPublic] at h
  split at h
  · simp at h
  · cases hd : Spec.Secp256k1.decompress key with
    | none => simp [hd] at h
    | some p =>
      rw [hd] at h
      change (Spec.Secp256k1.add p (Spec.Secp256k1.mul t Spec.Secp256k1.G)).compressed =
        some out at h
      cases hp : Spec.Secp256k1.add p (Spec.Secp256k1.mul t Spec.Secp256k1.G) with
      | infinity => simp [hp, Spec.Secp256k1.Point.compressed] at h
      | affine x y =>
        simp only [hp, Spec.Secp256k1.Point.compressed, Option.some.injEq] at h
        rw [← h]
        simp

/-- Lean can check a signature by the steps of SEC 1. The examples do so. -/
instance (Q : Spec.Secp256k1.Point) (digest : List UInt8) (r s : Nat) :
    Decidable (Spec.Secp256k1.Verifies Q digest r s) := by
  unfold Spec.Secp256k1.Verifies
  have (P : Spec.Secp256k1.Point) :
      Decidable (match P with | .infinity => False | .affine x _ => x.val % n = r) := by
    cases P <;> infer_instance
  infer_instance

open Classical in
noncomputable def library : core_rs.curve.Curve Unit where
  public_key _ secret := ok (answer 33#usize (publicKey (Meaning.number secret)))
  add _ secret tweak :=
    let sum := (Meaning.number tweak + Meaning.number secret) % n
    ok (if n ≤ Meaning.number tweak ∨ sum = 0 then none
      else answer 32#usize (some (Spec.bigEndian 32 sum)))
  tweak_public _ key tweak := ok (answer 33#usize
    (Spec.Secp256k1.tweakPublic (Meaning.bytes key.val) (Meaning.number tweak)))
  negate _ secret := ok (answer 32#usize (some (Spec.bigEndian 32 (n - Meaning.number secret))))
  sign _ secret digest := ok (answer 64#usize (if h : ∃ signature key,
    publicKey (Meaning.number secret) = some key ∧ Signed key (Meaning.bytes digest.val) signature
    then some h.choose else none))
  verify _ key digest signature := ok (decide
    (Signed (Meaning.bytes key.val) (Meaning.bytes digest.val) (Meaning.bytes signature.val)))

  sign_schnorr _ secret digest := ok (answer 64#usize (if h : ∃ signature key,
    publicKey (Meaning.number secret) = some key ∧
    Spec.Schnorr.Signed (key.drop 1) (Meaning.bytes digest.val) signature
    then some h.choose else none))
  verify_schnorr _ key digest signature := ok (decide
    (Spec.Schnorr.Signed (Meaning.bytes key.val) (Meaning.bytes digest.val) (Meaning.bytes signature.val)))

theorem library_laws : Meaning.CurveLaws library () where
  public_key secret := by
    simpa [library] using answer_bytes 33#usize _ (publicKey_length _)
  add secret tweak _ _ := by
    simp only [library, WP.spec_ok]
    split
    · rfl
    · have small : (Meaning.number tweak + Meaning.number secret) % n < 256 ^ 32 :=
        lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      have h := answer_bytes 32#usize
        (some (Spec.bigEndian 32 ((Meaning.number tweak + Meaning.number secret) % n)))
        (fun l e => by obtain rfl := Option.some.inj e; simp)
      have := congrArg (Option.map Spec.ofBigEndian) h
      simp only [Option.map_map, Option.map_some] at this
      rw [of_bigEndian _ _ small] at this
      exact this
  tweak_public key tweak := by
    simpa [library] using answer_bytes 33#usize _ (tweakPublic_length _ _)
  negate secret _ _ := by
    simp only [library, WP.spec_ok]
    have small : n - Meaning.number secret < 256 ^ 32 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
    have h := answer_bytes 32#usize (some (Spec.bigEndian 32 (n - Meaning.number secret)))
      (fun l e => by obtain rfl := Option.some.inj e; simp)
    have := congrArg (Option.map Spec.ofBigEndian) h
    simp only [Option.map_map, Option.map_some, of_bigEndian _ _ small] at this
    exact this
  sign _ _ := by simp [library]
  verify key digest signature := by simp [library]

  sign_schnorr _ _ := by simp [library]
  verify_schnorr key digest signature := by simp [library]

end Proofs.Laws
