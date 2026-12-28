import OxivaultSigner.Generated.Review
import OxivaultSigner.Meaning.File
import OxivaultSigner.Proofs.Basic
import OxivaultSigner.Spec.Review

/-! # How far change may go -/

open Aeneas Aeneas.Std Result
open core_rs.change (ChangeLimit Accounts)

namespace Proofs

open Spec

/-- What the limit knows about the accounts of the inputs, which use the keys at these paths. -/
def InAccounts (used : List KeyPath) : Accounts → Prop
  | .Unknown => used = []
  | .One account taproot => used ≠ [] ∧ ∀ p ∈ used, p.accountId = (taproot, account.val)
  | .Several => ∃ p ∈ used, ∃ q ∈ used, p.accountId ≠ q.accountId

/-- The limit stands for inputs that use the keys at these paths. -/
structure Knows (limit : ChangeLimit) (used : List KeyPath) : Prop where
  accounts : InAccounts used limit.accounts
  above : ∀ p ∈ used, p.index ≤ limit.highest_index.val
  reached : used = [] ∧ limit.highest_index.val = 0 ∨ ∃ p ∈ used, p.index = limit.highest_index.val

@[step]
theorem new_limit_spec : ChangeLimit.new ⦃ limit => Knows limit [] ⦄ := by
  simp only [ChangeLimit.new, WP.spec_ok]
  exact ⟨ rfl, by simp, .inl ⟨ rfl, rfl ⟩ ⟩

theorem same_account (path : core_rs.derive.KeyPath) (account : U32) (taproot : Bool) :
    core_rs.change.same_account path account taproot =
      ok (decide ((Meaning.path path).accountId = (taproot, account.val))) := by
  unfold core_rs.change.same_account
  split
  · rename_i h
    simp [Meaning.path, KeyPath.accountId, h]
  · rename_i h
    have ne : path.account.val ≠ account.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [Meaning.path, KeyPath.accountId, ne]

@[step]
theorem with_input_spec (limit : ChangeLimit) (path : core_rs.derive.KeyPath) (used : List KeyPath)
    (h : Knows limit used) :
    ChangeLimit.with_input limit path ⦃ next => Knows next (used ++ [Meaning.path path]) ⦄ := by
  obtain ⟨ accounts, highest ⟩ := limit
  obtain ⟨ h1, h2, h3 ⟩ := h
  have last : Meaning.path path ∈ used ++ [Meaning.path path] := by simp
  have index_is : (Meaning.path path).index = path.index.val := rfl
  -- The highest index does not depend on the accounts.
  have highest_next : ∀ next : Accounts, InAccounts (used ++ [Meaning.path path]) next →
      (if path.index > highest then ok { accounts := next, highest_index := path.index }
        else ok { accounts := next, highest_index := highest }) ⦃ next =>
          Knows next (used ++ [Meaning.path path]) ⦄ := by
    intro next a
    split
    · rename_i more
      have more : highest.val < path.index.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨ a, fun p hp => ?_, .inr ⟨ _, last, rfl ⟩ ⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact (h2 p hp).trans more.le
      · rw [List.mem_singleton.mp hp]; exact le_refl _
    · rename_i less
      have less : path.index.val ≤ highest.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨ a, fun p hp => ?_, .inr ?_ ⟩
      · rcases List.mem_append.mp hp with hp | hp
        · exact h2 p hp
        · rw [List.mem_singleton.mp hp]; exact less
      · rcases h3 with ⟨ -, zero ⟩ | ⟨ p, hp, e ⟩
        · exact ⟨ _, last, by simp only at zero ⊢; omega ⟩
        · exact ⟨ p, List.mem_append_left _ hp, e ⟩
  unfold ChangeLimit.with_input
  rcases accounts with _ | ⟨account, taproot⟩ | _
  · simp only [Std.bind_ok]
    refine highest_next (.One path.account path.taproot) ⟨ by simp, fun p hp => ?_ ⟩
    obtain rfl : used = [] := h1
    rw [List.mem_singleton.mp hp]; rfl
  · obtain ⟨ some_input, same ⟩ := h1
    simp only [same_account, Std.bind_ok, decide_eq_true_eq]
    split
    · rename_i e
      simp only [Std.bind_ok]
      refine highest_next (.One account taproot) ⟨ by simp, fun p hp => ?_ ⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact same p hp
      · rw [List.mem_singleton.mp hp, e]
    · rename_i other
      obtain ⟨ p, hp ⟩ := List.exists_mem_of_ne_nil _ some_input
      simp only [Std.bind_ok]
      refine highest_next .Several ⟨ p, List.mem_append_left _ hp, _, last, fun e => ?_ ⟩
      rw [same p hp] at e
      exact other e.symm
  · obtain ⟨ p, hp, q, hq, other ⟩ := h1
    simp only [Std.bind_ok]
    exact highest_next .Several ⟨ p, List.mem_append_left _ hp, q, List.mem_append_left _ hq, other ⟩

@[step]
theorem allows_spec (limit : ChangeLimit) (path : core_rs.derive.KeyPath) (used : List KeyPath)
    (h : Knows limit used) :
    ChangeLimit.allows limit path ⦃ r => r = true ↔ MayBeChange used (Meaning.path path) ⦄ := by
  obtain ⟨ accounts, highest ⟩ := limit
  obtain ⟨ h1, h2, h3 ⟩ := h
  unfold ChangeLimit.allows
  rcases accounts with _ | ⟨account, taproot⟩ | _
  · obtain rfl : used = [] := h1
    simp [MayBeChange]
  · obtain ⟨ some_input, same ⟩ := h1
    simp only
    split
    swap
    · rename_i no
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      exact fun h => no h.1
    rename_i change
    simp only [same_account, Std.bind_ok, decide_eq_true_eq]
    split
    swap
    · rename_i no
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h
      obtain ⟨ p, hp ⟩ := List.exists_mem_of_ne_nil _ some_input
      exact no ((h.2.1 p hp).symm.trans (same p hp))
    rename_i e
    split
    swap
    · rename_i far
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      exact fun h => far (by have : path.index.val < 100000 := h.2.2.1; scalar_tac)
    rename_i bounded
    have bound : path.index.val < 100000 := by scalar_tac
    have gap : core_rs.change.GAP.val = 100 := by simp [core_rs.change.GAP]
    step*
    simp only [decide_eq_true_eq, UScalar.le_equiv]
    have near : i.val ≤ i2.val ↔ path.index.val ≤ highest.val + 100 := by simp_all
    rw [near]
    constructor
    · intro le
      refine ⟨ change, fun p hp => by rw [same p hp, e], bound, ?_ ⟩
      rcases h3 with ⟨ none, - ⟩ | ⟨ p, hp, e ⟩
      · exact absurd none some_input
      · exact ⟨ p, hp, by rw [e]; exact le ⟩
    · rintro ⟨ -, -, -, p, hp, le ⟩
      exact le.trans (Nat.add_le_add_right (h2 p hp) _)
  · obtain ⟨ p, hp, q, hq, other ⟩ := h1
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => other ((h.2.1 p hp).trans (h.2.1 q hq).symm)

end Proofs
