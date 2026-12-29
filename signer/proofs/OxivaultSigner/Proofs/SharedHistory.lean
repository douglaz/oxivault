import OxivaultSigner.Proofs.Shared
import OxivaultSigner.Meaning.Shared

/-! # Every position on the way to a shared approval -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs shared_wallet shared_review
open Meaning.Shared Spec.Shared

namespace Proofs.Shared

private theorem visits {S : Type} {step : S → session.Key → S → Prop}
    {start finish : S} {seen : List S} (walk : Walk step start finish seen)
    (position : S → Nat) (valid : S → Prop) (zero : position start = 0) (first : valid start)
    (move : ∀ s k t, valid s → step s k t → valid t ∧ position t ≤ position s + 1) :
    valid finish ∧ ∀ i ≤ position finish, ∃ s ∈ seen, valid s ∧ position s = i := by
  induction walk with
  | start =>
    exact ⟨first, fun i le => ⟨start, List.mem_cons_self, first, by omega⟩⟩
  | @press here past key there _ pressed ih =>
    obtain ⟨now, bound⟩ := move here key there ih.1 pressed
    refine ⟨now, ?_⟩
    intro i le
    by_cases eq : position there = i
    · exact ⟨there, List.mem_cons_self, now, eq⟩
    obtain ⟨s, mem, ok, same⟩ := ih.2 i (by omega)
    exact ⟨s, List.mem_cons_of_mem _ mem, ok, same⟩

private def listLength (w : Wallet) : Nat :=
  w.signers.length + 2 + if w.required = w.signers.length then 1 else 0

private theorem page_count (s : WalletSession) (w : Wallet) (h : Represents s.wallet.descriptor w) :
    WalletSession.page_count s ⦃ n => n.val = listLength w ⦄ := by
  have count := h.count
  have small := h.valid.2.2.1
  unfold WalletSession.page_count
  simp only [descriptor.Descriptor.threshold, Std.bind_ok]
  step as ⟨i, hi⟩
  step as ⟨m, hm⟩
  step as ⟨b, hb⟩
  have one : b.val ≤ 1 := by rw [hb]; exact Bool.toNat_le _
  step as ⟨n, hn⟩
  have cast : m.val = w.required := by rw [hm, U8.cast_Usize_val_eq, h.required]
  rw [hn, hi, hb, listLength, count]
  simp [UScalar.eq_equiv, cast, count, Bool.toNat]

private theorem wallet_page (s : WalletSession) (w : Wallet)
    (h : Represents s.wallet.descriptor w) (inside : s.position.val < listLength w) :
    WalletSession.page s ⦃ r => match r with
      | Ok p => ListPage w s.wallet.own.val s.position.val p
      | Err _ => False ⦄ := by
  have count := h.count
  have small := h.valid.2.2.1
  unfold WalletSession.page
  have pair : descriptor.Descriptor.threshold s.wallet.descriptor ⦃ m n => m = s.wallet.descriptor.required ∧ n = s.wallet.descriptor.count ⦄ := by simp [descriptor.Descriptor.threshold]
  step with pair as ⟨m, n, hm, hn⟩
  subst m n
  split
  · rename_i first
    simp only [WP.spec_ok, ListPage]
    exact ⟨by rw [first]; rfl, h.required, count⟩
  rename_i later
  have pos : 0 < s.position.val := by scalar_tac
  split
  · rename_i signer
    step as ⟨i, hi⟩
    have lt : i.val < w.signers.length := by scalar_tac
    have named := List.getElem?_eq_getElem lt
    obtain ⟨k, origin, pub, _, fp, _, _, entry, size, _, path, key, _⟩ := h.entry _ _ named
    rw [entry]
    have enough : ¬ origin.len < 8#usize := by scalar_tac
    simp only [Std.bind_ok]
    change (if origin.len < 8#usize then ok (Err refusal.Refusal.DescriptorOrigin) else do
      let slice ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        origin { start := 8#usize }
      ok (Ok (WalletPage.Signer s.position (decide (i = s.wallet.own)) k.fingerprint slice pub))) ⦃ r =>
        match r with | Ok p => ListPage w s.wallet.own.val s.position.val p | Err _ => False ⦄
    rw [ite_eq_right enough]
    · step as ⟨slice, hs⟩
      refine ⟨rfl, pos, ?_, _, ?_, fp, ?_, key⟩
      · simp only [decide_eq_true_eq, UScalar.eq_equiv]
        omega
      · rw [← hi]; exact named
      · simpa [hs, Meaning.bytes] using path
  · rename_i beyond
    have more : w.signers.length < s.position.val := by scalar_tac
    unfold listLength at inside
    have cap : s.position.val < 9 := by split at inside <;> omega
    step as ⟨n, hn⟩
    step with page_count s w h as ⟨total, ht⟩
    unfold listLength at ht
    split
    · rename_i warn
      have less : n.val < total.val := warn
      simp only [WP.spec_ok, ListPage]
      split_ifs at * <;> omega
    · rename_i last
      have le : total.val ≤ n.val := Nat.le_of_not_gt last
      simp only [WP.spec_ok, ListPage]
      omega

private theorem list_press (s : WalletSession) (key : session.Key) (n : Usize)
    (count : WalletSession.page_count s = ok n) (inside : s.position.val < n.val) :
    WalletSession.press s key ⦃ r => match r with
      | .Reading next => next.wallet = s.wallet ∧ next.position.val < n.val ∧
          next.position.val ≤ s.position.val + 1
      | .Approved wallet => key = .Approve ∧ s.position.val + 1 = n.val ∧ wallet = s.wallet
      | .Cancelled => True ⦄ := by
  unfold WalletSession.press
  cases key
  · simp only
    step as ⟨i, hi⟩
    rw [count]
    simp only [Std.bind_ok]
    split <;> simp <;> scalar_tac
  · simp only
    split
    · step as ⟨i, hi⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp [inside]
  · simp only
    step as ⟨i, hi⟩
    rw [count]
    simp only [Std.bind_ok]
    split <;> simp [inside]; scalar_tac
  · simp

/-- The approved list is the original one. Its threshold, all numbered signers, the
unanimity warning when required and the final question were all current pages. -/
theorem list_history {first last : WalletSession} {seen : List WalletSession}
    {key : session.Key} {wallet : SharedWallet} {w : Wallet}
    (h : Represents first.wallet.descriptor w) (zero : first.position.val = 0)
    (walk : Walk listStep first last seen) (press : WalletSession.press last key = ok (.Approved wallet)) :
    key = .Approve ∧ wallet = first.wallet ∧ ListSeen w wallet.own.val last seen := by
  let valid := fun s : WalletSession => s.wallet = first.wallet ∧ s.position.val < listLength w
  have start : valid first := ⟨rfl, by rw [zero]; unfold listLength; omega⟩
  have move : ∀ s k t, valid s → listStep s k t → valid t ∧ t.position.val ≤ s.position.val + 1 := by
    rintro s k t ⟨same, lt⟩ next
    obtain ⟨n, count, eq⟩ := comes_back (page_count s w (by rw [same]; exact h))
    obtain ⟨r, e, result⟩ := comes_back (list_press s k n count (by omega))
    obtain rfl := Result.ok_injective (e.symm.trans next)
    obtain ⟨stays, bound, step⟩ := result
    exact ⟨⟨stays.trans same, bound.trans_eq eq⟩, step⟩
  obtain ⟨⟨same, lt⟩, all⟩ := visits walk (fun s => s.position.val) valid zero start move
  obtain ⟨n, count, eq⟩ := comes_back (page_count last w (by rw [same]; exact h))
  obtain ⟨r, e, result⟩ := comes_back (list_press last key n count (by omega))
  obtain rfl := Result.ok_injective (e.symm.trans press)
  obtain ⟨approve, final, original⟩ := result
  refine ⟨approve, original.trans same, by unfold listLength at eq; omega, ?_⟩
  intro i le
  obtain ⟨s, mem, ⟨stays, bound⟩, pos⟩ := all i le
  obtain ⟨r, e, page⟩ := comes_back (wallet_page s w (by rw [stays]; exact h) bound)
  rcases r with p | e
  · exact ⟨s, mem, pos, p, e, by rw [original, same, ← stays, ← pos]; exact page⟩
  · contradiction






private theorem pay_press (s : SharedPaymentSession) (key : session.Key)
    (inside : s.position.val = 0 ∨ s.position.val < s.count.val) :
    SharedPaymentSession.press s key ⦃ r => match r with
      | .Reading next => next.review = s.review ∧ next.count = s.count ∧
          (next.position.val = 0 ∨ next.position.val < s.count.val) ∧ next.position.val ≤ s.position.val + 1
      | .Approved request => key = .Approve ∧ s.position.val + 1 = s.count.val ∧
          request.review = s.review
      | .Cancelled => True ⦄ := by
  unfold SharedPaymentSession.press
  cases key
  · simp only
    step as ⟨i, hi⟩
    split <;> simp <;> scalar_tac
  · simp only
    split
    · step as ⟨i, hi⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp [inside]
  · simp only
    step as ⟨i, hi⟩
    split <;> simp [inside]; scalar_tac
  · simp

/-- Every position up to the approval was reached with exactly the original review. -/
theorem payment_history {r : SharedReview} {first last : SharedPaymentSession}
    {seen : List SharedPaymentSession} {key : session.Key} {request : SharedSigningRequest}
    (start : SharedPaymentSession.new r = ok (Ok first))
    (walk : Walk payStep first last seen)
    (press : SharedPaymentSession.press last key = ok (.Approved request)) :
    key = .Approve ∧ request.review = r ∧ last.position.val + 1 = first.count.val ∧
    ∀ i < first.count.val, ∃ s ∈ seen, s.review = r ∧ s.count = first.count ∧ s.position.val = i := by
  have init : first.review = r ∧ first.position.val = 0 := by
    unfold SharedPaymentSession.new at start
    cases result : shared_review.shared_pages r.facts using Result.cases with
    | ret v =>
      rw [result, Std.bind_ok] at start
      rcases v with n | e
      · simp only [branch_ok, Std.bind_ok] at start
        obtain rfl := core.result.Result.Ok.inj (Result.ok_injective start)
        exact ⟨rfl, rfl⟩
      · simp [branch_err, residual_err] at start
    | div => simp [result] at start
    | vis e k => simp [result] at start
  let valid := fun s : SharedPaymentSession =>
    s.review = r ∧ s.count = first.count ∧ (s.position.val = 0 ∨ s.position.val < first.count.val)
  have move : ∀ s k t, valid s → payStep s k t → valid t ∧ t.position.val ≤ s.position.val + 1 := by
    rintro s k t ⟨same, count, lt⟩ next
    obtain ⟨answer, e, result⟩ := comes_back (pay_press s k (by rw [count]; exact lt))
    obtain rfl := Result.ok_injective (e.symm.trans next)
    obtain ⟨review, size, bound, advance⟩ := result
    exact ⟨⟨review.trans same, size.trans count, by rw [← count]; exact bound⟩, advance⟩
  obtain ⟨⟨same, count, lt⟩, all⟩ := visits walk (fun s => s.position.val) valid init.2
    ⟨init.1, rfl, Or.inl init.2⟩ move
  obtain ⟨answer, e, result⟩ := comes_back (pay_press last key (by rw [count]; exact lt))
  obtain rfl := Result.ok_injective (e.symm.trans press)
  obtain ⟨approve, final, original⟩ := result
  rw [count] at final
  refine ⟨approve, original.trans same, final, ?_⟩
  intro i le
  obtain ⟨s, mem, ⟨review, size, _⟩, pos⟩ := all i (by omega)
  exact ⟨s, mem, review, size, pos⟩

end Proofs.Shared
