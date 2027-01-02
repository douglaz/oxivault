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
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs b space sum limit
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

end Proofs.Shared
