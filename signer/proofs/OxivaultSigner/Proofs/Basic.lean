import OxivaultSigner.Meaning.Bytes

/-! # Small tools for the proofs -/

open Aeneas Aeneas.Std Result

namespace Proofs

theorem branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
      ok (.Break (.Err e)) := rfl

theorem residual_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Runs Rust's `?` once it is known whether there is a value or a refusal. -/
macro "question_mark" : tactic =>
  `(tactic| simp only [Proofs.branch_ok, Proofs.branch_err, Proofs.residual_err, Std.bind_ok,
      Aeneas.Std.WP.spec_ok])

/-- A call that meets a specification comes back with a value. -/
theorem comes_back {α : Type} {call : Result α} {P : α → Prop} (h : call ⦃ P ⦄) :
    ∃ value, call = ok value ∧ P value := by
  cases call using Result.cases with
  | ret value => exact ⟨ value, rfl, by simpa using h ⟩
  | div => simp at h
  | vis e k => simp at h

end Proofs
