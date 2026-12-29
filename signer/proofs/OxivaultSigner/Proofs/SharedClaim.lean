import OxivaultSigner.Proofs.SharedInput

/-! # Acceptance of an exact shared claim -/

open Aeneas Aeneas.Std Result core_rs shared_review shared_script
open core.result.Result (Ok Err)
open Spec.Shared Meaning.Shared

namespace Proofs.Shared
variable {C : Type} {inst : curve.Curve C} {c : C}
    {wallet : shared_wallet.SharedWallet} {master : Spec.Bip32.PrivateKey}
    {w : Wallet} {s : Signer} {b : Branches}

private theorem origin_unique {fp : List UInt8} {a i j : Nat} {x y : Bool}
    (hi : i < 2^31) (hj : j < 2^31)
    (eq : sharedOrigin fp a x i = sharedOrigin fp a y j) : x = y ∧ i = j := by
  simp only [sharedOrigin, List.flatMap_append, List.append_cancel_left_eq,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at eq
  have both := List.append_inj eq (by simp)
  have first := littleEndian_inj (by split <;> decide) (by split <;> decide) both.1
  exact ⟨by cases x <;> cases y <;> simp_all, littleEndian_inj (by omega) (by omega) both.2⟩

theorem checked_key_complete (laws : Meaning.CurveLaws inst c) (h : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (map : Slice U8) (kind : U64) (script : Slice U8) (m : Spec.Map)
    (tail : List UInt8) (fits : m.Fits) (encoded : Meaning.bytes map.val = m.bytes ++ tail)
    (v : Witness) (valid : Spec.Shared.Matches w wallet.own.val wallet.account.val s m kind.val
      (Meaning.bytes script.val) v) (fieldOk : HasWitness m kind v.script) :
    checked_key inst c b map kind script ⦃ r => ∃ k, r = Ok (some k) ∧ Meaning.path k.path = v.path ⦄ := by
  obtain ⟨acct, tap, _, child, witness, funded, one⟩ := valid
  have small : v.path.index < 2^31 := by
    by_contra! big
    unfold childAt at child
    have bad : ∀ x, ckdPub x v.path.index = none := by intro x; rw [ckdPub, ite_eq_left big]
    simp [bad] at child
  unfold checked_key
  step with find_claim_spec map kind b.fingerprint m tail fits encoded as ⟨r, found⟩
  rw [cache.fp] at found
  unfold claimsIn at found
  rw [one] at found
  rcases r with (_ | cl) | e
  · contradiction
  swap
  · simp at found
  question_mark
  simp only [List.cons.injEq, claim, Spec.Claim.mk.injEq] at found
  obtain ⟨⟨isTap, data, origin⟩, _⟩ := found
  rw [← isTap]
  simp only [Bool.false_eq_true, ite_false, cache.account]
  have four : s.fingerprint.length = 4 := by rw [← cache.fp, bytes_length]; simp
  have mine : (Meaning.bytes cl.origin.val).take 4 = s.fingerprint := by
    rw [← origin]; exact List.take_left' four
  step with shared_path_spec cl.origin wallet.account h.own.1 as ⟨r, pathOk⟩
  rcases r with path | err
  swap
  · rw [mine] at pathOk
    exact False.elim (pathOk _ _ small four origin.symm)
  question_mark
  obtain ⟨a, notTap, low, eq⟩ := pathOk
  rw [mine] at eq
  obtain ⟨ch, idx⟩ := origin_unique low small (eq.symm.trans origin.symm)
  have pathEq : Meaning.path path = v.path := by
    cases v with
    | mk vp point script =>
      cases vp
      simp_all only [Meaning.path]
  rw [← ch, ← idx] at witness child
  obtain ⟨r, made, spec⟩ := comes_back (witness_spec laws wallet master w h path.change path.index)
  rcases r with ws | err
  swap
  · rw [witness] at spec; contradiction
  obtain ⟨bound, meaning, signer, derived, atIndex, own, point⟩ := spec
  obtain rfl := Option.some.inj (atIndex.symm.trans named)
  have key : Meaning.bytes ws.own_key.val = Meaning.bytes cl.data.val := by
    rw [own, Option.map_some] at child
    exact point.symm.trans ((Option.some.inj child).trans data)
  have bytes := Option.some.inj (meaning.symm.trans witness)
  obtain ⟨branch, call, indexed⟩ := cache.branch path.change
  unfold SharedWallet.witness_script at made
  rw [call] at made
  rcases branch with branchKeys | err
  swap
  · simp [branch_err, residual_err] at made
  simp only [Std.bind_ok, branch_ok, SharedWallet.witness, shared_wallet.SharedWallet.threshold,
    descriptor.Descriptor.threshold] at made
  simp only [lift, indexed, Std.bind_ok, branch_ok, cache.count, cache.required, cache.own]
  rw [← Std.bind_assoc]
  change (do
    let sl ← core.slice.index.SliceIndexRangeToUsizeSlice.index
      (T := descriptor.ExtendedPublicKey) { «end» := wallet.descriptor.count } branchKeys.to_slice
    sorted_children inst c sl wallet.own wallet.descriptor.required path.index) = ok (Ok ws) at made
  rw [made]
  question_mark
  step as ⟨different, compared⟩
  split
  · rename_i ne
    exact False.elim (compared.mp ne (by simpa only [Array.val_to_slice] using key))
  step with witness_program_spec ws bound as ⟨expected, programEq⟩
  step as ⟨diff, comparison⟩
  split
  · rename_i ne
    exact False.elim (comparison.mp ne (by rw [Array.val_to_slice, programEq, bytes, funded]))
  let field := if kind = keys.INPUT_KEY then IN_WITNESS_SCRIPT else OUT_WITNESS_SCRIPT
  have sel : (if kind = keys.INPUT_KEY then ok IN_WITNESS_SCRIPT else ok OUT_WITNESS_SCRIPT)
      = ok field := by unfold field; split <;> rfl
  rw [sel, Std.bind_ok]
  have allows : (kind ≠ keys.INPUT_KEY ∧ m.Has field.val none) ∨ m.Has field.val (some v.script) := by
    unfold HasWitness at fieldOk
    split at fieldOk
    · rename_i input; right; simpa [field, input, IN_WITNESS_SCRIPT] using fieldOk
    · rename_i output
      simpa [field, output, OUT_WITNESS_SCRIPT] using fieldOk
  step with find_spec map field m tail fits encoded as ⟨r, has⟩
  rcases r with (_ | value) | e
  · question_mark
    rcases allows with ⟨out, _⟩ | present
    · rw [ite_eq_right out, WP.spec_ok]; exact ⟨_, rfl, pathEq⟩
    · have contradiction_or_eq : False := by have := has_unique has present; contradiction
      exact False.elim contradiction_or_eq
  swap
  · exact False.elim (allows.elim (fun a => has _ a.2) (has _))
  question_mark
  obtain absent | present := allows
  · have := has_unique has absent.2; contradiction
  have same := Option.some.inj (has_unique has present)
  unfold WitnessScript.impl.bytes
  step as ⟨sl, hs⟩
  step as ⟨diff, cmp⟩
  split
  · rename_i ne
    exact False.elim (cmp.mp ne (by simpa [hs, Array.val_to_slice, List.slice, bytes] using same))
  simp only [WP.spec_ok]
  exact ⟨_, rfl, pathEq⟩




theorem no_claim {b : Branches} (cache : Cached inst c b wallet s)
    (map : Slice U8) (kind : U64) (script : Slice U8) (m : Spec.Map)
    (tail : List UInt8) (fits : m.Fits) (encoded : Meaning.bytes map.val = m.bytes ++ tail)
    (empty : Spec.claimsFor s.fingerprint kind.val m = []) :
    checked_key inst c b map kind script ⦃ r => r = Ok none ⦄ := by
  unfold checked_key
  step with find_claim_spec map kind b.fingerprint m tail fits encoded as ⟨r, found⟩
  rw [cache.fp] at found
  unfold claimsIn at found
  rw [empty] at found
  rcases r with (_ | cl) | e
  · question_mark
  · contradiction
  · simp at found


variable {file : psbt.Psbt} {p : Spec.Psbt} {t : Spec.Transaction}
    {m : Spec.Map} {input : Spec.Input} {spent : Spec.Output} {v : Witness}

theorem input_complete (laws : Meaning.CurveLaws inst c) (h : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (fileIs : IsFile file p t) (i : Usize)
    (atMap : p.inputs[i.val]? = some m) (atInput : t.inputs[i.val]? = some input)
    (short : m.length < Spec.maxFields)
    (spends : SpendsShared w wallet.own.val wallet.account.val s m input spent v) :
    checked_input inst c file b i ⦃ r => ∃ k value, r = Ok (k, value) ∧
      value.val = spent.amount ∧ Meaning.path k.path = v.path ⦄ := by
  obtain ⟨funds, previous, type, fieldOk, valid⟩ := spends
  unfold checked_input
  step with input_map_spec file i p t fileIs as ⟨r, contents⟩
  rcases r with map | e
  swap
  · simp [List.getElem?_eq_none contents] at atMap
  question_mark
  obtain ⟨actual, tail, eq, fits, encoded⟩ := contents
  obtain rfl := Option.some.inj (eq.symm.trans atMap)
  step with signature_room map actual tail fits encoded as ⟨r, room⟩
  rcases r with u | e
  swap
  · omega
  question_mark
  step with shared_funding_spec file i p t fileIs actual input atMap atInput as ⟨r, funded⟩
  rcases r with output | e
  swap
  · obtain ⟨bytes, present⟩ := previous
    exact False.elim (funded _ bytes present funds)
  question_mark
  obtain rfl := funding_unique funds funded.2
  step with find_spec map _ actual tail fits encoded as ⟨r, found⟩
  have ty : 3 = Spec.inSighashType := rfl
  rw [ty] at found
  rcases r with field | e
  swap
  · exact False.elim (type.elim (found _) (found _))
  question_mark
  step with check_sighash_type_spec field _ as ⟨r, sighash⟩
  rcases r with u | e
  swap
  · apply False.elim
    apply sighash
    simpa [Spec.sighashAll, digest.SIGHASH_ALL] using (repeats_iff found _).mp type
  question_mark
  step with checked_key_complete laws h named cache map keys.INPUT_KEY output.script
    actual tail fits encoded v (by simpa [keys.INPUT_KEY, Spec.inBip32Derivation, Meaning.output] using valid)
    (by simpa [HasWitness] using fieldOk) as ⟨r, key, eq, path⟩
  subst r
  question_mark
  exact ⟨_, _, rfl, rfl, path⟩

private theorem external_output {o : transactions.Output}
    (valid : (∃ a, Spec.IsAddress (Meaning.bytes o.script.val) a) ∨
      ∃ bs, Meaning.bytes o.script.val = 0x6a :: bs) :
    ∃ data, review.is_data o.script = ok data ∧
      (data = true ∨ ∃ text, address.address o.script = ok (Ok text)) := by
  obtain ⟨d, check, isData⟩ := comes_back (is_data_spec o.script)
  refine ⟨d, check, ?_⟩
  rcases valid with ⟨a, addr⟩ | data
  · obtain ⟨r, read, spec⟩ := comes_back (address_spec o.script)
    rcases r with text | err
    · exact .inr ⟨text, read⟩
    · exact False.elim (spec _ addr)
  · exact .inl (isData.mpr data)

theorem output_complete (laws : Meaning.CurveLaws inst c) (h : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (fileIs : IsFile file p t) {limit : change.ChangeLimit} {used : List Spec.KeyPath}
    (knows : Knows limit used) (i : Usize) {o : Spec.Output} {d : Spec.Destination}
    (atMap : p.outputs[i.val]? = some m) (atOut : t.outputs[i.val]? = some o)
    (goes : DestinationOf w wallet.own.val wallet.account.val s used m o d) :
    checked_output inst c file b limit i ⦃ r => ∃ answer, r = Ok answer ⦄ := by
  unfold checked_output
  simp only [psbt.Psbt.impl.transaction, Std.bind_ok]
  step with output_spec _ i t fileIs.transaction as ⟨r, output⟩
  rcases r with out | e
  swap
  · simp [List.getElem?_eq_none output] at atOut
  question_mark
  obtain rfl := Option.some.inj (atOut.symm.trans output)
  step as ⟨r, map⟩
  rcases r with a | e
  swap
  · simp [List.getElem?_eq_none map] at atMap
  question_mark
  obtain ⟨actual, tail, eq, fits, enc⟩ := map
  obtain rfl := Option.some.inj (eq.symm.trans atMap)
  have kind : keys.OUTPUT_KEY.val = Spec.outBip32Derivation := by
    simp [keys.OUTPUT_KEY, Spec.outBip32Derivation]
  have cases' : (∃ v, Spec.Shared.Matches w wallet.own.val wallet.account.val s actual
        keys.OUTPUT_KEY.val (Meaning.bytes out.script.val) v ∧ HasWitness actual keys.OUTPUT_KEY v.script)
      ∨ (Spec.claimsFor s.fingerprint keys.OUTPUT_KEY.val actual = [] ∧
        ((∃ a, Spec.IsAddress (Meaning.bytes out.script.val) a) ∨
          ∃ bs, Meaning.bytes out.script.val = 0x6a :: bs)) := by
    rw [kind]
    rcases d with path | ⟨path, text⟩ | addr | data
    · obtain ⟨v, own, field, _⟩ := goes
      exact .inl ⟨v, own, by simpa [HasWitness, keys.INPUT_KEY, keys.OUTPUT_KEY] using field⟩
    · obtain ⟨v, own, field, _⟩ := goes
      exact .inl ⟨v, own, by simpa [HasWitness, keys.INPUT_KEY, keys.OUTPUT_KEY] using field⟩
    · exact .inr ⟨goes.1, .inl ⟨addr, goes.2⟩⟩
    · exact .inr ⟨goes.1, .inr ⟨data, goes.2⟩⟩
  rcases cases' with ⟨v, own, field⟩ | ⟨empty, valid⟩
  · step with checked_key_complete laws h named cache a keys.OUTPUT_KEY out.script actual tail fits enc
      v own field as ⟨r, key, eq, _⟩
    subst r
    question_mark
    step with allows_spec limit key.path used knows as ⟨may, _⟩
    split <;> simp
  · step with no_claim cache a keys.OUTPUT_KEY out.script actual tail fits enc empty as ⟨r, eq⟩
    subst r
    question_mark
    obtain ⟨data, check, result⟩ := external_output (o := out) valid
    rw [check, Std.bind_ok]
    split
    · simp
    · rename_i no
      obtain ⟨text, read⟩ := result.resolve_left no
      simp [read, branch_ok]

end Proofs.Shared
