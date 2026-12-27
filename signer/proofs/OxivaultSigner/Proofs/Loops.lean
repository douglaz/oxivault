import OxivaultSigner.Proofs.Basic

/-! # Loops over a range of numbers -/

open Aeneas Aeneas.Std Result

namespace Proofs

/-- One round of `for _ in a..b`. -/
@[step]
theorem next_u64_spec (range : core.ops.range.Range U64) :
    core.iter.range.IteratorRange.next core.iter.range.StepU64 range ⦃ o range' =>
      (range.start.val < range.end.val ∧ o = some range.start ∧
        range'.start.val = range.start.val + 1 ∧ range'.end = range.end) ∨
      (range.end.val ≤ range.start.val ∧ o = none) ⦄ := by
  have h := core.iter.range.IteratorRange.next_UScalar_spec (ty := .U64)
    (cloneInst := core.clone.CloneU64) (partialOrdInst := core.cmp.PartialOrdU64)
    (fun _ => rfl) (fun _ _ => rfl) range
  apply WP.spec_mono h
  rintro ⟨ o, range' ⟩ ⟨ h1, h2 ⟩
  simp only [WP.uncurry'_pair]
  split_ifs at h1 with hlt
  · exact .inl ⟨ hlt, h1.1, h1.2, h2 ⟩
  · exact .inr ⟨ by omega, h1.1 ⟩

/-- One round of `for _ in a..b`. -/
@[step]
theorem next_u32_spec (range : core.ops.range.Range U32) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 range ⦃ o range' =>
      (range.start.val < range.end.val ∧ o = some range.start ∧
        range'.start.val = range.start.val + 1 ∧ range'.end = range.end) ∨
      (range.end.val ≤ range.start.val ∧ o = none) ⦄ := by
  have h := core.iter.range.IteratorRange.next_UScalar_spec (ty := .U32)
    (cloneInst := core.clone.CloneU32) (partialOrdInst := core.cmp.PartialOrdU32)
    (fun _ => rfl) (fun _ _ => rfl) range
  apply WP.spec_mono h
  rintro ⟨ o, range' ⟩ ⟨ h1, h2 ⟩
  simp only [WP.uncurry'_pair]
  split_ifs at h1 with hlt
  · exact .inl ⟨ hlt, h1.1, h1.2, h2 ⟩
  · exact .inr ⟨ by omega, h1.1 ⟩

@[step]
theorem next_usize_spec (range : core.ops.range.Range Usize) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize range ⦃ o range' =>
      (range.start.val < range.end.val ∧ o = some range.start ∧
        range'.start.val = range.start.val + 1 ∧ range'.end = range.end) ∨
      (range.end.val ≤ range.start.val ∧ o = none) ⦄ := by
  have h := core.iter.range.IteratorRange.next_UScalar_spec (ty := .Usize)
    (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
    (fun _ => rfl) (fun _ _ => rfl) range
  apply WP.spec_mono h
  rintro ⟨ o, range' ⟩ ⟨ h1, h2 ⟩
  simp only [WP.uncurry'_pair]
  split_ifs at h1 with hlt
  · exact .inl ⟨ hlt, h1.1, h1.2, h2 ⟩
  · exact .inr ⟨ by omega, h1.1 ⟩

end Proofs
