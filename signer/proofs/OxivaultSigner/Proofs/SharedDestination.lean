import OxivaultSigner.Proofs.SharedRows

/-! # The destination saved during shared review and displayed afterwards -/

open Aeneas Aeneas.Std Result core_rs shared_review
open core.result.Result (Ok Err)
open Spec Spec.Shared Meaning.Shared

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}
variable {file : psbt.Psbt} {p : Psbt} {t : Spec.Transaction}
    {wallet : shared_wallet.SharedWallet} {master : Bip32.PrivateKey} {w : Spec.Shared.Wallet}
    {s : Signer} {b : Branches} {limit : change.ChangeLimit} {used : List Spec.KeyPath}

def category : Destination → Pays
  | .change _ => .Change
  | .own _ _ => .Ours
  | .address _ => .Others
  | .data _ => .Data

def selected (k : keys.WalletKey) : Option keys.WalletKey :=
  if k.tap_script.val[1]? = some 32#u8 then some k else none

def Displays (limit : change.ChangeLimit) (k : keys.WalletKey) (o : Spec.Output)
    (d : Destination) : Prop :=
  ∃ out result, Meaning.output out = o ∧ shown out (selected k) limit = ok (Ok result) ∧
    result.amount.val = o.amount ∧ Meaning.destination result.destination = d ∧
    Readable result.destination

private theorem empty : selected keys.WalletKey.EMPTY = none := by
  simp [selected, keys.WalletKey.EMPTY, Array.repeat_val, List.replicate]

private theorem mine (k : keys.WalletKey) (script : List UInt8)
    (h : Meaning.bytes k.tap_script.val = program script) : selected k = some k := by
  have e := congrArg (fun l : List UInt8 => l[1]?) h
  obtain ⟨x, atX, eq⟩ := Option.map_eq_some_iff.mp
    (show (k.tap_script.val[1]?).map Meaning.byte = some 32 by
      simpa [Meaning.bytes, program] using e)
  have same : x = 32#u8 := byte_injective eq
  unfold selected
  rw [atX, same, ite_eq_left rfl]

theorem checked_output_sound (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (h : IsFile file p t) (knows : Knows limit used) (i : Usize)
    {m : Map} {o : Spec.Output} (hm : p.outputs[i.val]? = some m) (ho : t.outputs[i.val]? = some o) :
    checked_output inst c file b limit i ⦃ r => match r with
      | Ok (key, amount, pays) => ∃ d, amount.val = o.amount ∧ pays = category d ∧
          DestinationOf w wallet.own.val wallet.account.val s used m o d ∧ Displays limit key o d
      | Err _ => True ⦄ := by
  unfold checked_output
  simp only [psbt.Psbt.impl.transaction, Std.bind_ok]
  step with output_spec _ i t h.transaction as ⟨r, atOutput⟩
  rcases r with out | e
  swap
  · question_mark
  question_mark
  obtain rfl := Option.some.inj (ho.symm.trans atOutput)
  step as ⟨r, map⟩
  rcases r with a | e
  swap
  · question_mark
  question_mark
  obtain ⟨map, tail, atMap, fits, enc⟩ := map
  have maps := Option.some.inj (atMap.symm.trans hm)
  subst map
  step with checked_key_sound laws b wallet master w s bound named cache a keys.OUTPUT_KEY
    out.script m tail fits enc as ⟨r, claim⟩
  have kind : keys.OUTPUT_KEY.val = outBip32Derivation := by simp [keys.OUTPUT_KEY, outBip32Derivation]
  rcases r with (_ | k) | e
  · question_mark
    rw [kind] at claim
    obtain ⟨data, check, isData⟩ := comes_back (is_data_spec out.script)
    rw [check, Std.bind_ok]
    split
    · rename_i yes
      obtain ⟨bs, script⟩ := isData.mp yes
      have len := congrArg List.length script
      simp only [bytes_length, List.length_cons] at len
      simp only [WP.spec_ok]
      refine ⟨.data bs, rfl, rfl, ⟨claim, script⟩, out, ?_⟩
      rw [empty, shown, check, Std.bind_ok, ite_eq_left yes]
      have okSlice := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        ⟨1#usize⟩ out.script (by scalar_tac)
      obtain ⟨rest, cut, eq⟩ := comes_back okSlice
      rw [Slice.index_SliceIndexRangeFromUsizeSliceInst, cut, Std.bind_ok]
      refine ⟨_, rfl, rfl, rfl, ?_, trivial⟩
      change Destination.data (Meaning.bytes rest.val) = _
      rw [eq.1, Meaning.bytes, List.map_drop]
      change Destination.data ((Meaning.bytes out.script.val).drop 1) = _
      rw [script]; rfl
    · rename_i no
      obtain ⟨r, call, spec⟩ := comes_back (address_spec out.script)
      rw [call]
      rcases r with text | e
      swap
      · question_mark
      question_mark
      obtain ⟨addr, valid, holds⟩ := spec
      refine ⟨.address addr, rfl, rfl, ⟨claim, valid⟩, out, ⟨out.amount, .Address text⟩,
        rfl, ?_, rfl, ?_, addr, holds⟩
      · simp [empty, shown, check, no, call, branch_ok]
      · simp [Meaning.destination, holds_text holds]
  · question_mark
    obtain ⟨bytes, _, witness, eq, result⟩ := claim
    have field : m.Has 1 none ∨ m.Has 1 (some bytes) := by
      simpa [HasWitness, keys.OUTPUT_KEY, keys.INPUT_KEY] using witness
    rw [kind] at result
    have script := result.2.2.2.2.2.1
    have sel := mine k bytes (eq.trans script)
    obtain ⟨may, call, allow⟩ := comes_back (allows_spec limit k.path used knows)
    rw [call, Std.bind_ok]
    split
    · rename_i yes
      simp only [WP.spec_ok]
      refine ⟨.change (Meaning.path k.path), rfl, rfl, ⟨_, result, field, rfl, allow.mp yes⟩,
        out, ⟨out.amount, .Change k.path⟩, rfl, ?_, rfl, rfl, trivial⟩
      simp [sel, shown, call, yes]
    · rename_i no
      simp only [WP.spec_ok]
      obtain ⟨r, displayed, addr⟩ := comes_back (address_spec out.script)
      rcases r with text | e
      swap
      · rw [script] at addr
        have len : (sha256 bytes).length = 32 := sha256_length _
        exact False.elim (addr (segwitAddress 0 (sha256 bytes)) (Or.inr (Or.inr
          ⟨0, _, by simp [ValidProgram, len], by rw [Spec.witnessScript, len]; rfl, rfl⟩)))
      obtain ⟨a, valid, holds⟩ := addr
      refine ⟨.own (Meaning.path k.path) a, rfl, rfl,
        ⟨_, result, field, rfl, fun h => no (allow.mpr h), valid⟩,
        out, ⟨out.amount, .OwnAddress k.path text⟩, rfl, ?_, rfl, ?_, a, holds⟩
      · simp [sel, shown, call, no, displayed, branch_ok]
      · simp [Meaning.destination, holds_text holds]
  · question_mark




theorem output_injective {a b : transactions.Output} (h : Meaning.output a = Meaning.output b) :
    a = b := by
  cases a; cases b
  simp only [Meaning.output, Spec.Output.mk.injEq, bytes_injective] at h
  obtain ⟨amount, script⟩ := h
  exact congrArg₂ _ (UScalar.eq_of_val_eq amount) (by rw [Slice.eq_iff]; exact script)

end Proofs.Shared
