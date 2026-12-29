import OxivaultSigner.Proofs.SharedInput
import OxivaultSigner.Proofs.SharedFile

/-! # What remains in the input slots after review -/

open Aeneas Aeneas.Std Result core_rs shared_review
open core.result.Result (Ok Err)
open Spec Spec.Shared Meaning.Shared

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}
variable {file : psbt.Psbt} {p : Psbt} {t : Spec.Transaction}
    {wallet : shared_wallet.SharedWallet} {master : Bip32.PrivateKey} {w : Spec.Shared.Wallet}
    {s : Signer} {b : Branches}

structure InputRows (wallet : shared_wallet.SharedWallet) (w : Spec.Shared.Wallet) (s : Signer)
    (p : Psbt) (t : Spec.Transaction) (ks : Slice keys.WalletKey) (inputs : List Spent) : Prop where
  row : ∀ i, i < inputs.length →
    ∃ (m : Map) (input : Spec.Input) (spent : Spec.Output) (script : List UInt8) (k : keys.WalletKey),
      p.inputs[i]? = some m ∧ t.inputs[i]? = some input ∧ ks.val[i]? = some k ∧
      inputs[i]? = some (spent, ⟨Meaning.path k.path, Meaning.bytes k.public_key.val, script⟩) ∧
      m.length < maxFields ∧ script.length ≤ 173 ∧
      SpendsShared w wallet.own.val wallet.account.val s m input spent
        ⟨Meaning.path k.path, Meaning.bytes k.public_key.val, script⟩

def usedPaths (inputs : List Spent) := inputs.map (·.2.path)

private theorem input_loop (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (h : IsFile file p t) (it : core.ops.range.Range Usize) (space : Slice keys.WalletKey)
    (sum : U64) (limit : change.ChangeLimit) (inputs : List Spent)
    (last : it.end.val = p.inputs.length) (size : space.val.length = p.inputs.length)
    (pos : it.start.val = inputs.length) (inside : it.start.val ≤ p.inputs.length)
    (amount : sum.val = total (inputs.map (·.1))) (small : sum.val ≤ maxMoney)
    (known : Knows limit (usedPaths inputs)) (rows : InputRows wallet w s p t space inputs) :
    review_inputs_loop inst it c file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.inputs file.outputs b space sum limit
      ⦃ r after => after.val.length = p.inputs.length ∧ match r with
        | Ok (paid, lim) => ∃ all : List Spent, all.length = p.inputs.length ∧
            paid.val = total (all.map (·.1)) ∧ paid.val ≤ maxMoney ∧
            Knows lim (usedPaths all) ∧ InputRows wallet w s p t after all
        | Err _ => True ⦄ := by
  unfold review_inputs_loop
  step as ⟨o, next, info⟩
  rcases info with ⟨lt, rfl, hs, he⟩ | ⟨ge, rfl⟩
  swap
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨size, inputs, by omega, amount, small, known, rows⟩
  simp only
  have hm := List.getElem?_eq_getElem (l := p.inputs) (i := it.start.val) (by omega)
  have hi := List.getElem?_eq_getElem (l := t.inputs) (i := it.start.val)
    (by rw [← h.valid.inputMaps]; omega)
  step with checked_input_sound laws b wallet master w s bound named cache file it.start p t h _ _ hm hi
    as ⟨r, checked⟩
  rcases r with ⟨k, value⟩ | e
  swap
  · question_mark; exact ⟨size, trivial⟩
  question_mark
  obtain ⟨room, script, short, spends⟩ := checked
  step with with_input_spec limit k.path _ known as ⟨lim, knows⟩
  step with add_spec sum value small as ⟨r, added⟩
  rcases r with paid | e
  swap
  · question_mark; exact ⟨size, trivial⟩
  question_mark
  step as ⟨space', hu⟩
  have vals : space'.val = space.val.set it.start.val k := by rw [hu]; simp
  let spent : Spent := (⟨value.val, Meaning.bytes k.tap_script.val⟩,
    ⟨Meaning.path k.path, Meaning.bytes k.public_key.val, script⟩)
  refine input_loop laws bound named cache h next space' paid lim (inputs ++ [spent])
    (by rw [he, last]) (by rw [vals, List.length_set, size]) (by simp [hs, pos]) (by omega)
    ?_ added.2 ?_ ⟨?_⟩
  · simp [total, spent, added.1, amount]
  · simpa [usedPaths, spent] using knows
  · intro i before
    rw [List.length_append, List.length_singleton] at before
    by_cases eq : i = it.start.val
    · subst i
      refine ⟨_, _, _, _, k, hm, hi, ?_, ?_, room, short, spends⟩
      · rw [vals, List.getElem?_set_self (by omega)]
      · rw [pos, List.getElem?_append_right (by omega), Nat.sub_self]; rfl
    · obtain ⟨m, input, output, script, key, atM, atIn, atK, atSpent, rest⟩ := rows.row i (by omega)
      refine ⟨_, _, _, _, _, atM, atIn, ?_, ?_, rest⟩
      · simp [vals, Ne.symm eq, atK]
      · rw [List.getElem?_append_left (by omega)]; exact atSpent
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega


theorem inputs_sound (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (h : IsFile file p t) (space : Slice keys.WalletKey)
    (size : space.val.length = p.inputs.length) :
    review_inputs inst c file b space ⦃ r after => after.val.length = p.inputs.length ∧
      match r with
      | Ok (paid, lim) => ∃ all : List Spent, all.length = p.inputs.length ∧
          paid.val = total (all.map (·.1)) ∧ paid.val ≤ maxMoney ∧
          Knows lim (usedPaths all) ∧ InputRows wallet w s p t after all
      | Err _ => True ⦄ := by
  unfold review_inputs
  step as ⟨limit, hl⟩
  exact input_loop laws bound named cache h ⟨0#usize, space.len⟩ space 0#u64 limit []
    size size rfl (Nat.zero_le _) rfl (by simp [Spec.maxMoney]) hl ⟨by simp⟩

private theorem bind_success {α β : Type} {f : Result α} {g : α → Result β} {v : β}
    (h : (Std.bind f g) = ok v) : ∃ a, f = ok a ∧ g a = ok v := by
  cases f using Result.cases with
  | ret a => exact ⟨a, rfl, by simpa only [Std.bind_ok] using h⟩
  | div => simp at h
  | vis e k => simp at h


private theorem public_cache (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s)
    (valid : Derive.IsMaster wallet.master master)
    {left right}
    (l : shared_script.SharedWallet.branch inst wallet c false = ok (Ok left))
    (r : shared_script.SharedWallet.branch inst wallet c true = ok (Ok right)) :
    Cached inst c ⟨Array.make 2#usize [left,right], wallet.master.fingerprint, wallet.account,
      wallet.own, wallet.descriptor.required, wallet.descriptor.count⟩ wallet s := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
  · obtain ⟨_, other, root, _, atOwn, _, pub, fp, _⟩ := bound.own
    obtain rfl := Option.some.inj (atOwn.symm.trans named)
    obtain ⟨k, pk, f⟩ := valid.fingerprint
    obtain rfl := Option.some.inj (pk.symm.trans pub)
    exact f.trans fp.symm
  · intro change
    let a := Array.make 2#usize [left,right]
    obtain ⟨key, indexed, eq⟩ := comes_back (Array.index_usize_spec a
      (UScalar.cast_fromBool .Usize change) (by simp [a]; scalar_tac))
    cases change
    · refine ⟨left, l, ?_⟩
      rw [indexed, eq]; simp [a, UScalar.cast_fromBool_val_eq]
    · refine ⟨right, r, ?_⟩
      rw [indexed, eq]; simp [a, UScalar.cast_fromBool_val_eq]

theorem reviewed_slots (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (valid : Derive.IsMaster wallet.master master)
    (h : IsFile file p t) {space after : Slice keys.WalletKey} {review : SharedReview}
    (made : SharedReview.new inst c wallet file space = ok (Ok review, after)) :
    review.facts.file = file ∧ review.facts.wallet.master = wallet.master ∧
    review.account = wallet.account ∧ ∃ inputs,
      InputRows wallet w s p t review.facts.wallet.keys inputs ∧
      Slots file review.facts.wallet.keys p t inputs wallet.account.val := by
  unfold SharedReview.new at made
  simp only [psbt.Psbt.impl.transaction, unsigned.UnsignedTransaction.impl.input_count,
    unsigned.UnsignedTransaction.impl.output_count, Std.bind_ok] at made
  split at made
  · simp at made
  obtain ⟨n, add, made⟩ := bind_success made
  split at made
  · simp at made
  obtain ⟨(_ | _), _, made⟩ := bind_success made <;>
    simp only [branch_ok, branch_err, residual_err, Std.bind_ok] at made
  swap
  · simp at made
  obtain ⟨(⟨height, delay⟩ | _), _, made⟩ := bind_success made <;>
    simp only [branch_ok, branch_err, residual_err, Std.bind_ok] at made
  swap
  · simp at made
  simp only [shared_wallet.SharedWallet.threshold, descriptor.Descriptor.threshold, Std.bind_ok] at made
  obtain ⟨(left | _), l, made⟩ := bind_success made <;>
    simp only [branch_ok, branch_err, residual_err, Std.bind_ok] at made
  swap
  · simp at made
  obtain ⟨(right | _), r, made⟩ := bind_success made <;>
    simp only [branch_ok, branch_err, residual_err, Std.bind_ok] at made
  swap
  · simp at made
  have cache := public_cache bound named valid l r
  simp only [shared_wallet.SharedWallet.fingerprint, derive.Master.impl.fingerprint,
    shared_wallet.SharedWallet.impl.account, Std.bind_ok] at made
  obtain ⟨⟨slots, back⟩, idx, made⟩ := bind_success made
  obtain ⟨⟨(⟨paid, lim⟩ | _), written⟩, checked, made⟩ := bind_success made <;> simp [branch_ok, branch_err, residual_err] at made
  obtain ⟨⟨outputs, back'⟩, idx', made⟩ := bind_success made
  obtain ⟨⟨(totals | _), dest⟩, _, made⟩ := bind_success made <;> simp [branch_ok, branch_err, residual_err] at made
  split at made
  · simp at made
  obtain ⟨all, read, made⟩ := bind_success made
  obtain ⟨fee, _, made⟩ := bind_success made
  cases Result.ok_injective made
  refine ⟨rfl, rfl, rfl, ?_⟩
  have cnt : file.transaction.input_count.val = p.inputs.length := by
    rw [h.valid.inputMaps]; exact h.transaction.input_count
  have sum : n.val = file.transaction.input_count.val + file.transaction.output_count.val := by
    have e := UScalar.add_equiv file.transaction.input_count file.transaction.output_count
    rw [add] at e
    exact e.2.1


  have enough : n.val ≤ space.val.length := by scalar_tac
  have first := core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    ⟨file.transaction.input_count⟩ space (by scalar_tac)
  rw [← Slice.index_mut_SliceIndexRangeToUsizeSliceInst, idx, WP.spec_ok, WP.uncurry'_pair] at first
  obtain ⟨_, size, saved⟩ := first
  have input := inputs_sound laws bound named cache h slots (by exact size.trans cnt)
  rw [checked, WP.spec_ok, WP.uncurry'_pair] at input
  obtain ⟨len, inputs, number, _, _, _, rows⟩ := input




  have len1 : (back written).val.length = space.val.length := by
    rw [saved]; simp
  have second := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    ⟨file.transaction.input_count, n⟩ (back written) (by scalar_tac) (by scalar_tac)
  rw [idx', WP.spec_ok, WP.uncurry'_pair] at second
  obtain ⟨_, _, put⟩ := second
  have len2 : (back' dest).val.length = space.val.length := by
    rw [put, Slice.setSlice!_val]; simp [len1]
  have final := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨n⟩ (back' dest)
    (by scalar_tac)
  rw [read, WP.spec_ok] at final
  have pref : all.val.take p.inputs.length = written.val := by
    rw [final.1, List.slice, List.drop_zero, List.take_take, Nat.min_eq_left (show p.inputs.length ≤ n.val - 0 by omega),
      put, Slice.setSlice!_val, cnt]
    have keep : ((back written).val.setSlice! p.inputs.length dest.val).take p.inputs.length =
        (back written).val.take p.inputs.length := by
      simp only [List.setSlice!]
      rw [List.take_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
    rw [keep, saved]
    simpa [len] using Long.take_setSlice space.val written.val 0 (by omega)
  have atAll : InputRows wallet w s p t all inputs := by
    constructor
    intro i lt
    obtain ⟨m, input, spent, script, key, map, tx, atKey, rest⟩ := rows.row i lt
    refine ⟨_, _, _, _, _, map, tx, ?_, rest⟩
    rw [← List.getElem?_take_of_lt (by omega : i < p.inputs.length), pref, atKey]
  refine ⟨inputs, atAll, h, number, ?_⟩
  intro i lt
  obtain ⟨m, input, spent, script, key, row⟩ := atAll.row i (by omega)
  exact ⟨m, input, spent, script, key, w, wallet.own.val, s, row⟩

end Proofs.Shared
