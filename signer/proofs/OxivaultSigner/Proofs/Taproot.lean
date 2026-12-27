import OxivaultSigner.Generated.Taproot
import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Spec.Taproot

/-! # Single-key Taproot outputs -/

open Aeneas Aeneas.Std Result core_rs.taproot
open Meaning (bytes number CurveLaws)
open Spec.Taproot
open Spec.Secp256k1 (publicKey n)

namespace Proofs.Taproot

@[step]
theorem tagged_hash_spec (tag message : Slice U8) :
    tagged_hash tag message ⦃ h => bytes h.val = taggedHash (bytes tag.val) (bytes message.val) ⦄ := by
  unfold tagged_hash
  step as ⟨ prefixHash, hp ⟩
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  simp only [lift, Std.bind_ok]
  step with update_hashing h _ _ hh as ⟨ h1, k1 ⟩
  step with update_hashing h1 _ _ k1 as ⟨ h2, k2 ⟩
  step with update_hashing h2 _ _ k2 as ⟨ h3, k3 ⟩
  step with finish_spec_sha h3 _ k3 as ⟨ d, hd ⟩
  simpa only [Array.val_to_slice, List.nil_append, hp, taggedHash] using hd

variable {C : Type} {inst : core_rs.curve.Curve C} {c : C}

theorem pay_to_spec (output : Array U8 33#usize) :
    pay_to output ⦃ s => bytes s.val = [0x51, 0x20] ++ (bytes output.val).drop 1 ⦄ := by
  unfold pay_to
  step as ⟨ first, h1 ⟩
  step as ⟨ second, h2 ⟩
  step as ⟨ dst, back, hd, hd', hb ⟩
  step as ⟨ src, hs ⟩
  rw [Derive.copy_whole _ _ _ (by simp [hs]; scalar_tac)]
  simp only [Std.bind_ok, WP.spec_ok, hb, h2, h1]
  rw [hs, Array.val_to_slice]
  have len : output.val.length = 33 := by simp
  simp [Array.set_val_eq, Array.repeat_val, List.setSlice!, List.replicate, len, Meaning.bytes]
  exact ⟨rfl, rfl⟩

theorem tag_eq : bytes [84#u8, 97#u8, 112#u8, 84#u8, 119#u8, 101#u8, 97#u8, 107#u8] =
    "TapTweak".toList.map (fun c => UInt8.ofNat c.toNat) := rfl

theorem tweak_secret_spec (laws : CurveLaws inst c) (secret : Array U8 32#usize) :
    tweak_secret inst c secret ⦃ r => r.map number = tweakSecret (number secret) ⦄ := by
  unfold tweak_secret
  step with laws.public_key secret as ⟨ o, h ⟩
  rw [tweakSecret, ← h]
  rcases o with - | P
  · simp
  have valid := Derive.has_public_key h.symm
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, lift, Std.bind_ok]
  step as ⟨ i, hi ⟩
  have head : (bytes P.val).head? = some (Meaning.byte i) := by
    rw [hi, List.head?_eq_getElem?]
    simp [Meaning.bytes]
  have parity : (bytes P.val).head? = some 2 ↔ i = 2#u8 := by
    rw [head, Option.some.injEq]
    exact byte_injective.eq_iff
  simp only [parity]
  split
  · step as ⟨ x, hx ⟩
    step as ⟨ t, ht ⟩
    simp only [hx, Array.val_to_slice, Array.make_val, Meaning.bytes, List.map_drop] at ht
    have eq : number t = tweak (bytes P.val) := by
      rw [number, Meaning.bytes, ht, tweak]
      exact congrArg Spec.ofBigEndian (congrArg (fun tag =>
        taggedHash tag ((bytes P.val).drop 1)) tag_eq)
    rw [← eq]
    exact laws.add secret t valid.1 valid.2
  · step with laws.negate secret valid.1 valid.2 as ⟨ neg, hn ⟩
    rcases neg with - | d
    · simp at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    step as ⟨ x, hx ⟩
    step as ⟨ t, ht ⟩
    simp only [hx, Array.val_to_slice, Array.make_val, Meaning.bytes, List.map_drop] at ht
    have eq : number t = tweak (bytes P.val) := by
      rw [number, Meaning.bytes, ht, tweak]
      exact congrArg Spec.ofBigEndian (congrArg (fun tag =>
        taggedHash tag ((bytes P.val).drop 1)) tag_eq)
    rw [← eq, ← hn]
    exact laws.add d t (by omega) (by omega)


theorem script_spec (laws : CurveLaws inst c) (secret : Array U8 32#usize) :
    taproot_script inst c secret ⦃ r =>
      r.map (fun s => bytes s.val) = script (number secret) ⦄ := by
  unfold taproot_script
  step with tweak_secret_spec laws secret as ⟨ key, hk ⟩
  rw [script, outputKey, ← hk]
  rcases key with - | d
  · simp
  step with laws.public_key d as ⟨ Q, hQ ⟩
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← hQ]
  rcases Q with - | P
  · simp
  step with pay_to_spec P as ⟨ s, hs ⟩
  simp [hs]

end Proofs.Taproot
