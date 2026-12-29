import OxivaultSigner.Proofs.SharedOutputs

/-! # A shared review describes one payment -/

open Aeneas Aeneas.Std Result core_rs shared_review
open core.result.Result (Ok Err)
open Spec Spec.Shared Meaning.Shared

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}
variable {file : psbt.Psbt} {p : Psbt} {t : Spec.Transaction}
    {wallet : shared_wallet.SharedWallet} {master : Bip32.PrivateKey} {w : Spec.Shared.Wallet}
    {s : Signer} {ds : List Destination}

def OutputView (facts : review.Facts) (told : Told) : Prop :=
  ∀ i, shown_at facts i ⦃ answer => match answer with
    | Ok shown => told.outputs[i.val]? = some (shown.amount.val, Meaning.destination shown.destination)
        ∧ Readable shown.destination
    | Err _ => told.outputs.length ≤ i.val ⦄

theorem output_view (facts : review.Facts) (h : IsFile facts.file p t)
    (len : ds.length = t.outputs.length)
    (saved : Saved facts.limit t.outputs ds (facts.wallet.keys.val.drop p.inputs.length))
    (spent : List Spec.Output) : OutputView facts (tells t spent ds) := by
  intro i
  have cnt : facts.file.transaction.input_count.val = p.inputs.length := by
    rw [h.valid.inputMaps]; exact h.transaction.input_count
  unfold shown_at
  simp only [psbt.Psbt.impl.transaction, Std.bind_ok]
  step with output_spec _ i t h.transaction as ⟨r, atOutput⟩
  rcases r with out | e
  swap
  · question_mark; simpa [tells, len] using atOutput
  question_mark
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atOutput
  have hd := List.getElem?_eq_getElem (l := ds) (i := i.val) (by omega)
  obtain ⟨key, atKey, stored, result, same, rendered, amount, destination, readable⟩ :=
    row_at saved atOutput hd
  obtain rfl := output_injective same
  rw [List.getElem?_drop] at atKey
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp atKey
  simp only [unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  step as ⟨j, sum⟩
  have pos : j.val = p.inputs.length + i.val := by omega
  step as ⟨k, slot⟩
  have ek : k = key := by simpa [pos, value] using slot
  rw [ek]
  step as ⟨tag, atTag⟩
  have owned : (if tag = 32#u8 then ok (some key) else ok none) = ok (selected key) := by
    unfold selected
    rw [List.getElem?_eq_getElem (by simp), ← atTag]
    split <;> rename_i htag <;> simp [htag]
  rw [owned, Std.bind_ok, rendered]
  simp only [WP.spec_ok, tells]
  refine ⟨?_, readable⟩
  rw [amount, destination]
  simp [List.getElem?_zip_eq_some, atOutput]

private theorem spends {inputs : List Spent} {ks : Slice keys.WalletKey}
    (rows : InputRows wallet w s p t ks inputs) (len : inputs.length = p.inputs.length)
    (maps : p.inputs.length = t.inputs.length) :
    (∀ m ∈ p.inputs, m.length < maxFields) ∧
    List.Forall₂ (fun (m, i) (o, v) => SpendsShared w wallet.own.val wallet.account.val s m i o v)
      (p.inputs.zip t.inputs) inputs := by
  constructor
  · intro m mem
    obtain ⟨i, lt, eq⟩ := List.getElem_of_mem mem
    obtain ⟨a, _, _, _, _, atA, _, _, _, room, _⟩ := rows.row i (by omega)
    rw [List.getElem?_eq_getElem lt, eq] at atA
    exact Option.some.inj atA ▸ room
  · apply List.forall₂_iff_get.mpr
    refine ⟨by simp [len, maps], ?_⟩
    intro i lt hi
    obtain ⟨a, input, o, script, k, h1, h2, _, h3, _, _, ok⟩ := rows.row i hi
    rw [List.getElem?_eq_getElem (by omega)] at h1 h2 h3
    simp only [List.get_eq_getElem]
    rw [List.getElem_zip, Option.some.inj h1, Option.some.inj h2, Option.some.inj h3]
    exact ok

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

private theorem locks (h : IsFile file p t) :
    review.check_locks file.transaction ⦃ r => match r with
      | Ok (height, blocks) => (∀ i ∈ t.inputs, i.NoTimeDelay) ∧ t.effectiveLock < 500000000 ∧
          height.val = t.effectiveLock ∧ blocks.val = t.longestDelay
      | Err _ => ¬ ((∀ i ∈ t.inputs, i.NoTimeDelay) ∧ t.effectiveLock < 500000000) ⦄ := by
  unfold review.check_locks
  simp only [unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  exact check_locks_loop_spec file.transaction t h.transaction
    ⟨0#usize, file.transaction.input_count⟩ false 0#u32 h.transaction.input_count
    (by simp) (by simp) (by simp)

structure Reviewed (r : SharedReview) (wallet : shared_wallet.SharedWallet)
    (w : Spec.Shared.Wallet) (s : Signer) (file : psbt.Psbt) (p : Psbt)
    (t : Spec.Transaction) (inputs : List Spent) (ds : List Destination) : Prop where
  same : r.facts.file = file
  key : r.facts.wallet.master = wallet.master
  account : r.account = wallet.account
  threshold : r.required.val = w.required
  count : r.signers.val = w.signers.length
  rows : InputRows wallet w s p t r.facts.wallet.keys inputs
  slots : Slots file r.facts.wallet.keys p t inputs wallet.account.val
  payment : Payment w wallet.own.val wallet.account.val s p.bytes p t inputs ds
  shows : Shows r (tells t (inputs.map (·.1)) ds)
  view : OutputView r.facts (tells t (inputs.map (·.1)) ds)
  found : Found r.facts.payments.val r.facts.has_payment r.facts.has_own
    ((t.outputs.map Spec.Output.amount).zip ds)

theorem review_sound (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (valid : Derive.IsMaster wallet.master master)
    (h : IsFile file p t) {space after : Slice keys.WalletKey} {review : SharedReview}
    (made : SharedReview.new inst c wallet file space = ok (Ok review, after)) :
    ∃ inputs ds, Reviewed review wallet w s file p t inputs ds := by
  unfold SharedReview.new at made
  simp only [psbt.Psbt.impl.transaction, unsigned.UnsignedTransaction.impl.input_count,
    unsigned.UnsignedTransaction.impl.output_count, Std.bind_ok] at made
  split at made
  · simp at made
  rename_i nonzero
  obtain ⟨n, add, made⟩ := bind_success made
  split at made
  · simp at made
  obtain ⟨(_ | _), distinct, made⟩ := bind_success made <;>
    simp only [branch_ok, branch_err, residual_err, Std.bind_ok] at made
  swap
  · simp at made
  obtain ⟨(⟨height, delay⟩ | _), locked, made⟩ := bind_success made <;>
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
  obtain ⟨⟨(totals | _), dest⟩, outputsOk, made⟩ := bind_success made <;> simp [branch_ok, branch_err, residual_err] at made
  split at made
  · simp at made
  obtain ⟨all, read, made⟩ := bind_success made
  obtain ⟨fee, feeEq, made⟩ := bind_success made
  cases Result.ok_injective made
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
  obtain ⟨len, inputs, number, incoming, possible, knows, rows⟩ := input

  have len1 : (back written).val.length = space.val.length := by
    rw [saved]; simp
  have second := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
    ⟨file.transaction.input_count, n⟩ (back written) (by scalar_tac) (by scalar_tac)
  rw [idx', WP.spec_ok, WP.uncurry'_pair] at second
  obtain ⟨_, sz, put⟩ := second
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

  have ocnt := h.transaction.output_count
  have sizeOut : outputs.val.length = t.outputs.length := by
    change outputs.val.length = n.val - file.transaction.input_count.val at sz
    omega
  have output := outputs_sound laws bound named cache h knows outputs sizeOut
  rw [outputsOk, WP.spec_ok, WP.uncurry'_pair] at output
  obtain ⟨dlen, ds, goes, save, outgoing, others, ours, found⟩ := output
  have savedAll : all.val.drop p.inputs.length = dest.val := by
    have eq := Long.take_setSlice (back written).val dest.val p.inputs.length (by omega)
    have nEq : n.val = p.inputs.length + dest.val.length := by omega
    simp only [final.1, List.slice, Nat.sub_zero, List.drop_zero, put, Slice.setSlice!_val,
      cnt, nEq, eq]
    rw [List.drop_append_of_le_length (by simp; omega)]
    simp [len1, Nat.min_eq_left (by omega : p.inputs.length ≤ space.val.length)]
  have noDup := refuse_duplicates_spec _ t h.transaction
  rw [distinct, WP.spec_ok] at noDup
  have lock := locks h
  rw [locked, WP.spec_ok] at lock
  obtain ⟨delays, low, heightEq, delayEq⟩ := lock
  have sub := UScalar.sub_equiv paid totals.all
  rw [feeEq] at sub
  have le : totals.all.val ≤ paid.val := sub.1
  have feeSum : paid.val = fee.val + totals.all.val := sub.2.1
  obtain ⟨room, funded⟩ := spends atAll number h.valid.inputMaps
  simp only [OutputRows, List.drop_zero] at goes
  have length : ds.length = t.outputs.length := by
    simpa [h.valid.outputMaps] using goes.length_eq.symm
  have payment : Payment w wallet.own.val wallet.account.val s p.bytes p t inputs ds :=
    ⟨⟨h.valid, rfl⟩, h.small, room,
      fun e => nonzero (UScalar.eq_of_val_eq (by rw [ocnt, e]; rfl)), noDup, low, delays,
      funded, goes, incoming ▸ possible, by rw [← outgoing]; exact incoming ▸ le⟩
  refine ⟨inputs, ds, rfl, rfl, rfl, bound.list.required, bound.list.count, atAll,
    ⟨h, number, ?_⟩, payment, ?_, ?_, found⟩
  · intro i lt
    obtain ⟨m, input, spent, script, key, row⟩ := atAll.row i (by omega)
    exact ⟨m, input, spent, script, key, w, wallet.own.val, s, row⟩
  · refine ⟨?_, others, ours, ⟨fee, rfl, ?_⟩, heightEq, delayEq⟩
    · intro i
      unfold SharedReview.output
      apply WP.spec_mono (output_view _ h length (by dsimp; rw [savedAll]; exact save) _ i)
      rintro (_ | _) result
      · exact result.1
      · exact result
    · change fee.val = total (inputs.map (·.1)) - total t.outputs
      omega
  · apply output_view _ h length
    change Saved lim t.outputs ds (all.val.drop p.inputs.length)
    rw [savedAll]; exact save

end Proofs.Shared
