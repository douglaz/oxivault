import OxivaultSigner.Generated.Review
import OxivaultSigner.Proofs.Basic
import OxivaultSigner.Spec.Review

/-! # Amounts and the fee -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal)

namespace Proofs

theorem max_money : core_rs.money.MAX_MONEY.val = Spec.maxMoney := by
  simp [core_rs.money.MAX_MONEY, Spec.maxMoney]

@[step]
theorem add_spec (total amount : U64) (h : total.val ≤ Spec.maxMoney) :
    core_rs.money.add total amount ⦃ r =>
      match r with
      | .Ok sum => sum.val = total.val + amount.val ∧ sum.val ≤ Spec.maxMoney
      | .Err _ => Spec.maxMoney < total.val + amount.val ⦄ := by
  unfold core_rs.money.add
  have hm := max_money
  have hv : Spec.maxMoney = 2100000000000000 := rfl
  step*

end Proofs
