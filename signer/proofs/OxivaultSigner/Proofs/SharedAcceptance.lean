import OxivaultSigner.Proofs.SharedReview

/-! # A specified shared payment passes review -/

open Aeneas Aeneas.Std Result core_rs shared_review
open core.result.Result (Ok Err)
open Spec Spec.Shared Meaning.Shared

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}
    {file : psbt.Psbt} {p : Psbt} {t : Spec.Transaction}
    {wallet : shared_wallet.SharedWallet} {master : Bip32.PrivateKey} {w : Spec.Shared.Wallet}
    {s : Signer} {b : Branches}

private theorem accept_inputs (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (h : IsFile file p t) (it : core.ops.range.Range Usize) (space : Slice keys.WalletKey)
    (sum : U64) (limit : change.ChangeLimit) (used : List Spec.KeyPath) (rest : List Spent)
    (last : it.end.val = p.inputs.length) (size : space.val.length = p.inputs.length)
    (known : Knows limit used) (room : ∀ m ∈ p.inputs, m.length < maxFields)
    (rows : List.Forall₂ (fun (m, i) (o, v) => SpendsShared w wallet.own.val wallet.account.val s m i o v)
      ((p.inputs.zip t.inputs).drop it.start.val) rest)
    (small : sum.val + total (rest.map (·.1)) ≤ maxMoney) :
    review_inputs_loop inst it c file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs b space sum limit
      ⦃ r after => after.val.length = p.inputs.length ∧ ∃ paid lim, r = Ok (paid, lim) ∧
        paid.val = sum.val + total (rest.map (·.1)) ∧ Knows lim (used ++ usedPaths rest) ⦄ := by
  unfold review_inputs_loop
  step as ⟨o, next, info⟩
  rcases info with ⟨lt, rfl, hs, he⟩ | ⟨ge, rfl⟩
  swap
  · rw [List.drop_eq_nil_of_le (by simp; omega)] at rows
    cases rows
    exact by simpa [usedPaths, total] using And.intro size known
  have hm := List.getElem?_eq_getElem (l := p.inputs) (i := it.start.val) (by omega)
  have hi := List.getElem?_eq_getElem (l := t.inputs) (i := it.start.val)
    (by rw [← h.valid.inputMaps]; omega)
  rw [zip_drop hm hi] at rows
  cases rows with
  | cons spend more =>
    rename_i pair tail
    rcases pair with ⟨spent, v⟩
    simp only [List.map_cons, total_cons] at small ⊢
    step with input_complete laws bound named cache h it.start hm hi
      (room _ (List.getElem_mem _)) spend as ⟨r, k, value, eq, amount, path⟩
    subst r
    question_mark
    step with with_input_spec limit k.path _ known as ⟨lim, knows⟩
    step with add_spec sum value (by omega) as ⟨r, added⟩
    rcases r with paid | e
    swap
    · omega
    question_mark
    step as ⟨space', hu⟩
    have len : space'.val.length = p.inputs.length := by rw [hu]; simp [size]
    rw [path] at knows
    apply WP.spec_mono (accept_inputs laws bound named cache h next space' paid lim _ tail
      (by rw [he, last]) len knows room (by rw [hs]; exact more) (by omega))
    rintro ⟨r, after⟩ ⟨len, n, l, eq, sumEq, k⟩
    refine ⟨len, n, l, eq, by omega, ?_⟩
    simpa [usedPaths] using k
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega



variable {bytes : List UInt8} {inputs : List Spent} {ds : List Destination}

theorem inputs_complete (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (h : IsFile file p t) (space : Slice keys.WalletKey) (size : space.val.length = p.inputs.length)
    (pay : Payment w wallet.own.val wallet.account.val s bytes p t inputs ds) :
    review_inputs inst c file b space ⦃ r after => after.val.length = p.inputs.length ∧
      ∃ paid lim, r = Ok (paid, lim) ∧ paid.val = total (inputs.map (·.1)) ∧
        Knows lim (usedPaths inputs) ⦄ := by
  unfold review_inputs
  step as ⟨limit, hl⟩
  simpa using accept_inputs laws bound named cache h ⟨0#usize, space.len⟩ space 0#u64 limit []
    inputs size size hl pay.signatureRoom pay.spends (by simpa using pay.possible)

theorem review_complete (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s)
    (h : IsFile file p t) (space : Slice keys.WalletKey)
    (size : t.inputs.length + t.outputs.length ≤ space.val.length)
    (pay : Payment w wallet.own.val wallet.account.val s bytes p t inputs ds) :
    SharedReview.new inst c wallet file space ⦃ r _ => ∃ review, r = Ok review ⦄ := by
  unfold SharedReview.new
  simp only [psbt.Psbt.impl.transaction, unsigned.UnsignedTransaction.impl.input_count,
    unsigned.UnsignedTransaction.impl.output_count, Std.bind_ok]
  have ni := h.transaction.input_count
  have no := h.transaction.output_count
  have maps := h.valid.inputMaps
  have nonzero : 0 < t.outputs.length := List.length_pos_iff.mpr pay.outputs
  split
  · scalar_tac
  step as ⟨n, hn⟩
  split
  · scalar_tac
  step with refuse_duplicates_spec _ t h.transaction as ⟨r, distinct⟩
  rcases r with u | e
  swap
  · exact False.elim (distinct pay.distinctInputs)
  question_mark
  unfold review.check_locks
  simp only [unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  step with check_locks_loop_spec file.transaction t h.transaction
    ⟨0#usize, file.transaction.input_count⟩ false 0#u32 ni (by simp) (by simp) (by simp) as ⟨r, locks⟩
  rcases r with ⟨height, delay⟩ | e
  swap
  · exact False.elim (locks ⟨pay.noTimeDelay, pay.heightOnly⟩)
  question_mark
  obtain ⟨left, l⟩ := branch_returns laws wallet w bound.list false
  obtain ⟨right, r⟩ := branch_returns laws wallet w bound.list true
  obtain ⟨fp, call, valid⟩ := comes_back (wallet_fingerprint_spec bound named)
  have cache := public_cache wallet s valid l r
  simp only [shared_wallet.SharedWallet.threshold, descriptor.Descriptor.threshold, l, r, call,
    shared_wallet.SharedWallet.impl.account, Std.bind_ok]
  step as ⟨slots, back, _, len, saved⟩
  have len : slots.val.length = p.inputs.length := by scalar_tac
  step with inputs_complete laws bound named cache h slots len pay
    as ⟨answer, written, count, paid, lim, eq, incoming, knows⟩
  subst answer
  question_mark
  have preserved : (back written).val.length = space.val.length := by rw [saved]; simp
  step as ⟨outputs, back', _, sz, put⟩
  have sz : outputs.val.length = t.outputs.length := by scalar_tac
  step with outputs_sound laws bound named cache h knows outputs sz as ⟨answer, dest, len, result⟩
  have possible := pay.possible
  have covered := pay.covered
  rcases answer with totals | e
  swap
  · have tooMuch := result ds pay.goesTo
    exact False.elim (Nat.not_lt_of_le (le_trans covered possible) tooMuch)
  question_mark
  obtain ⟨_, _, _, all, _⟩ := result
  have le : totals.all.val ≤ paid.val := by rw [all, incoming]; exact covered
  split
  · rename_i more
    exact False.elim (Nat.not_lt_of_le le ((UScalar.lt_equiv _ _).mp more))
  have enough : (back' dest).val.length = space.val.length := by
    rw [put, Slice.setSlice!_val]; simp [preserved]
  step as ⟨all, _⟩
  step as ⟨fee, _⟩
  exact ⟨_, rfl⟩

end Proofs.Shared
