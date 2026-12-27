import OxivaultSigner.Proofs.Wire

/-! # Comparing bytes -/

open Aeneas Aeneas.Std Result
open Spec

namespace Proofs

theorem u8_ne_spec (x y : U8) : core.cmp.PartialEqU8.ne x y ⦃ b => b ↔ ¬ (x = y) ⦄ := by
  simp

@[step]
theorem array_eq_spec {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r =>
      r = true ↔ Meaning.bytes a.val = Meaning.bytes b.val ⦄ := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a.to_slice b.to_slice
    u8_ne_spec
  have same : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [same]
  apply WP.spec_mono h
  intro r hr
  rw [hr, bytes_injective, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice]

@[step]
theorem array_ne_spec {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ r =>
      r = true ↔ Meaning.bytes a.val ≠ Meaning.bytes b.val ⦄ := by
  unfold core.array.equality.PartialEqArray.ne
  step as ⟨ r, h ⟩
  cases r <;> simp_all

@[step]
theorem slice_eq_spec (a b : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b ⦃ r =>
      r = true ↔ Meaning.bytes a.val = Meaning.bytes b.val ⦄ := by
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b u8_ne_spec)
  intro r hr
  rw [hr, bytes_injective, Slice.eq_iff]

@[step]
theorem slice_ne_spec (a b : Slice U8) :
    core.cmp.impls.PartialEqShared.ne
      (core_rs.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b ⦃ r =>
      r = true ↔ Meaning.bytes a.val ≠ Meaning.bytes b.val ⦄ := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 a b u8_ne_spec
  simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default]
  step with h as ⟨ r, hr ⟩
  rw [Ne, bytes_injective, ← Slice.eq_iff, ← hr]
  simp

end Proofs
