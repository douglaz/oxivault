
import OxivaultSigner.Proofs.SharedSign
import OxivaultSigner.Proofs.Signing

/-! # Signing every reviewed shared input and copying the file -/

open Aeneas Aeneas.Std Result core_rs shared_review
open core.result.Result (Ok Err)
open Spec Spec.Shared Meaning.Shared

namespace Proofs.Shared

abbrev Spent := Spec.Output × Spec.Shared.Witness

/-- All entries describe the same file and the slots checked by the input loop. -/
structure Slots (file : psbt.Psbt) (keys : Slice keys.WalletKey)
    (p : Psbt) (t : Spec.Transaction) (inputs : List Spent) (account : Nat) : Prop where
  encoded : IsFile file p t
  length : inputs.length = p.inputs.length
  row : ∀ i, i < p.inputs.length →
    ∃ (m : Map) (input : Spec.Input) (spent : Spec.Output) (script : List UInt8)
      (k : core_rs.keys.WalletKey) (w : Spec.Shared.Wallet) (own : Nat) (s : Signer),
      p.inputs[i]? = some m ∧ t.inputs[i]? = some input ∧ keys.val[i]? = some k ∧
      inputs[i]? = some (spent, ⟨Meaning.path k.path, Meaning.bytes k.public_key.val, script⟩) ∧
      m.length < maxFields ∧ script.length ≤ 173 ∧
      SpendsShared w own account s m input spent
        ⟨Meaning.path k.path, Meaning.bytes k.public_key.val, script⟩

variable {C : Type} {inst : curve.Curve C} {c : C}
variable {file : psbt.Psbt} {ks : Slice keys.WalletKey} {p : Psbt}
    {t : Spec.Transaction} {inputs : List Spent} {account : Nat}
    {master : Bip32.PrivateKey} {branches : Array PrivateBranch 2#usize}

private def Done (inst : curve.Curve C) (c : C) (master : Bip32.PrivateKey)
    (t : Spec.Transaction) (inputs : List Spent) (space : Slice signed.Signature) (n : Nat) : Prop :=
  ∀ i < n, ∃ sig raw input spent, space.val[i]? = some sig ∧ t.inputs[i]? = some input ∧
    inputs[i]? = some spent ∧ Checked inst c master t input spent raw ∧
    Meaning.signature sig = der raw ∧ FitsBuffer sig

private theorem sign_loop (laws : Meaning.CurveLaws inst c) (slots : Slots file ks p t inputs account)
    (cache : PrivateBranches master account branches) (it : core.ops.range.Range Usize)
    (space : Slice signed.Signature) (last : it.end.val = p.inputs.length)
    (size : space.val.length = p.inputs.length)
    (done : Done inst c master t inputs space it.start.val) :
    make_signatures_loop inst it c file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs ks branches space
      ⦃ r after => after.val.length = p.inputs.length ∧ match r with
        | Ok _ => Done inst c master t inputs after p.inputs.length
        | Err _ => True ⦄ := by
  unfold make_signatures_loop
  step as ⟨o, next, result⟩
  rcases result with ⟨lt, rfl, hs, he⟩ | ⟨ge, rfl⟩
  swap
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨size, fun i hi => done i (by omega)⟩
  simp only
  obtain ⟨m, input, spent, script, k, w, own, s, hm, hi, hk, hspent, _, short, reviewed⟩ :=
    slots.row it.start.val (by omega)
  obtain ⟨r, made, _⟩ := comes_back (shared_to_sign_spec file ks it.start p t slots.encoded m input
    hm hi script reviewed.2.2.2.1 (by omega) k hk)
  change shared_to_sign _ _ _ = _ at made
  erw [made]
  rcases r with item | e
  swap
  · question_mark; exact ⟨size, trivial⟩
  question_mark
  obtain ⟨r, signedEq, _⟩ := comes_back (checked_shared_signature laws branches item cache.valid)
  rw [signedEq]
  rcases r with sig | e
  swap
  · question_mark; exact ⟨size, trivial⟩
  question_mark
  obtain ⟨raw, derEq, lo, hi', checked⟩ := signed_input laws file ks it.start p t slots.encoded
    m input hm hi k hk w own account s spent script short reviewed master branches cache item made sig signedEq
  step as ⟨updated, hu⟩
  have vals : updated.val = space.val.set it.start.val sig := by rw [hu]; simp
  apply sign_loop laws slots cache next updated (by rw [he, last]) (by rw [vals, List.length_set, size])
  intro i bound
  rw [hs] at bound
  by_cases eq : i = it.start.val
  · subst i
    exact ⟨sig, raw, input, _, by rw [vals, List.getElem?_set_self (by omega)], hi,
      hspent, checked, derEq, lo, hi'⟩
  · obtain ⟨sg, rd, input, spent, atSig, rest⟩ := done i (by omega)
    exact ⟨sg, rd, input, spent, by simp [vals, Ne.symm eq, atSig], rest⟩
termination_by it.end.val - it.start.val
decreasing_by rw [hs, he]; omega


private def newMaps (p : Psbt) (inputs : List Spent) (raw : List (List UInt8)) (n : Nat) :=
  List.zipWith (fun m field => m ++ [field]) (p.inputs.drop n)
    (List.zipWith (fun (_, w) sig => partialSig w.point (der sig)) (inputs.drop n) (raw.drop n))

private theorem maps_next {raw : List (List UInt8)} {n : Nat} {m : Map} {spent : Spent}
    {sig : List UInt8} (hm : p.inputs[n]? = some m) (hs : inputs[n]? = some spent)
    (hr : raw[n]? = some sig) :
    newMaps p inputs raw n = (m ++ [partialSig spent.2.point (der sig)]) ::
      newMaps p inputs raw (n+1) := by
  have next {α : Type} {l : List α} {a : α} (h : l[n]? = some a) :
      l.drop n = a :: l.drop (n+1) := by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact List.drop_eq_getElem_cons lt
  simp only [newMaps, next hm, next hs, next hr, List.zipWith_cons_cons]

private theorem write_loop (slots : Slots file ks p t inputs account)
    (space : Slice signed.Signature) (size : space.val.length = p.inputs.length)
    (raw : List (List UInt8)) (sigs : space.val.map Meaning.signature = raw.map der)
    (fits : ∀ s ∈ space.val, FitsBuffer s)
    (it : core.ops.range.Range Usize) (last : it.end.val = p.inputs.length)
    (out : Slice U8) (at' : Usize) (copied : List UInt8) (written : Written out at' copied) :
    write_shared_inputs_loop it file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs ks space out at'
      ⦃ r after => match r with
        | Ok j => Written after j (copied ++ (newMaps p inputs raw it.start.val).flatMap Map.bytes)
        | Err _ => True ⦄ := by
  unfold write_shared_inputs_loop
  step as ⟨o, next, result⟩
  rcases result with ⟨lt, rfl, hs, he⟩ | ⟨ge, rfl⟩
  swap
  · simp [newMaps, List.drop_eq_nil_of_le (show p.inputs.length ≤ it.start.val by omega), written]
  simp only
  obtain ⟨m, input, spent, script, k, w, own, s, hm, hi, hk, hspent, room, _, reviewed⟩ :=
    slots.row it.start.val (by omega)
  have hraw : raw.length = p.inputs.length := by
    have eq := congrArg List.length sigs
    simp only [List.length_map] at eq
    omega
  have hsig := List.getElem?_eq_getElem (l := raw) (i := it.start.val) (by omega)
  rw [maps_next hm hspent hsig, List.flatMap_cons]
  step with input_map_spec file it.start p t slots.encoded as ⟨r, hmap⟩
  rcases r with map | e
  swap
  · question_mark; trivial
  question_mark
  obtain ⟨actual, tail, indexed, good, encoded⟩ := hmap
  obtain rfl := Option.some.inj (indexed.symm.trans hm)
  have inside := (List.getElem?_eq_some_iff.mp hk).choose
  step as ⟨key, keyAt⟩
  have same : key = k := keyAt.trans (List.getElem?_eq_some_iff.mp hk).choose_spec
  subst k
  step as ⟨signature, sigAt⟩
  have member : signature ∈ space.val := by rw [sigAt]; exact List.getElem_mem ..
  have derEq : Meaning.signature signature = der raw[it.start.val] := by
    have eq := congrArg (fun l => l[it.start.val]?) sigs
    simp [List.getElem?_map, hsig, ← sigAt, List.getElem?_eq_getElem
      (by omega : it.start.val < space.val.length)] at eq
    simpa [sigAt] using eq
  have legacy : key.path.taproot = false := reviewed.2.2.2.2.2.1
  step with write_shared_input_spec map out key signature at' actual tail encoded good
    (Nat.le_of_lt room) legacy (fits _ member) copied written as ⟨r, out1, _, proof⟩
  rcases r with pos | e
  swap
  · question_mark; trivial
  question_mark
  have prefixWritten := proof.2
  simp only [signatureField, Meaning.key, Meaning.path, legacy, Bool.false_eq_true,
    ite_false, Spec.originKey, derEq] at prefixWritten
  apply WP.spec_mono (write_loop slots space size raw sigs fits next (by rw [he, last])
    out1 pos _ prefixWritten)
  rintro ⟨r | e, after⟩ result
  · simpa only [hs, List.append_assoc] using result
  · trivial
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega

private theorem write_all (slots : Slots file ks p t inputs account)
    (space : Slice signed.Signature) (size : space.val.length = p.inputs.length)
    (raw : List (List UInt8)) (sigs : space.val.map Meaning.signature = raw.map der)
    (fits : ∀ s ∈ space.val, FitsBuffer s) (out : Slice U8) :
    write_shared file ks space out ⦃ r after => match r with
      | Ok j => j.val ≤ after.val.length ∧
          ∃ signed, SignedPayment p inputs raw signed ∧ (Meaning.bytes after.val).take j.val = signed.bytes
      | Err _ => True ⦄ := by
  unfold write_shared
  step with put_spec out 0#usize file.head [] ⟨by simp, by simp⟩ as ⟨r, out1, _, first⟩
  rcases r with at1 | e
  swap
  · question_mark; trivial
  question_mark
  rw [List.nil_append] at first
  unfold write_shared_inputs
  simp only
  step with write_loop slots space size raw sigs fits ⟨0#usize, space.len⟩ size out1 at1 _ first
    as ⟨r, out2, middle⟩
  rcases r with at2 | e
  swap
  · question_mark; trivial
  question_mark
  apply WP.spec_mono (put_spec out2 at2 _ _ middle)
  rintro ⟨j | e, after⟩ ⟨_, result⟩
  swap
  · trivial
  simp only [WP.uncurry'_pair]
  have length : raw.length = p.inputs.length := by
    have eq := congrArg List.length sigs
    simp only [List.length_map] at eq
    omega
  refine ⟨by rw [result.1]; exact result.le, _, ⟨length, slots.length, rfl⟩, ?_⟩
  rw [result.1, result.2, slots.encoded.head, slots.encoded.outputs]
  simp [Psbt.addToInputs, Psbt.bytes, newMaps]

private theorem gather (slots : Slots file ks p t inputs account)
    (space : Slice signed.Signature) (size : space.val.length = p.inputs.length)
    (done : Done inst c master t inputs space p.inputs.length) :
    ∃ raws, List.Forall₂ (fun (input, spent) sig => Checked inst c master t input spent sig)
      (t.inputs.zip inputs) raws ∧ space.val.map Meaning.signature = raws.map der ∧
      ∀ s ∈ space.val, FitsBuffer s := by
  have length : (t.inputs.zip inputs).length = space.val.length := by
    simp [List.length_zip, size, slots.length, slots.encoded.valid.inputMaps]
  have collected := Signing.collect
    (P := fun (input, spent) sig => Checked inst c master t input spent sig)
    (Q := FitsBuffer) (f := Meaning.signature) (g := der) (t.inputs.zip inputs) space.val
  have all : ∀ (i : Nat) (x : Spec.Input × Spent), (t.inputs.zip inputs)[i]? = some x →
      ∃ s raw, space.val[i]? = some s ∧ Checked inst c master t x.1 x.2 raw ∧
        Meaning.signature s = der raw ∧ FitsBuffer s := by
    intro i x hx
    have lt := (List.getElem?_eq_some_iff.mp hx).choose
    obtain ⟨sig, raw, input, spent, sigAt, atIn, atSpent, checked, encoded, fit⟩ :=
      done i (by omega)
    have same : (t.inputs.zip inputs)[i]? = some (input, spent) := by
      simp [List.getElem?_zip_eq_some, atIn, atSpent]
    obtain rfl := Option.some.inj (hx.symm.trans same)
    exact ⟨sig, raw, sigAt, checked, encoded, fit⟩
  simpa [length] using collected all

private theorem private_cache (m : Bip32.PrivateKey) (account : Nat)
    (a : derive.PrivateKey) (left right : PrivateBranch)
    (path : Bip32.derive m (accountPath account) = some (Meaning.privateKey a))
    (l : match left with
      | Ok key => Derive.Valid key ∧ Bip32.ckdPriv (Meaning.privateKey a) 0 = some (Meaning.privateKey key)
      | Err _ => Bip32.ckdPriv (Meaning.privateKey a) 0 = none)
    (r : match right with
      | Ok key => Derive.Valid key ∧ Bip32.ckdPriv (Meaning.privateKey a) 1 = some (Meaning.privateKey key)
      | Err _ => Bip32.ckdPriv (Meaning.privateKey a) 1 = none) :
    PrivateBranches m account (Array.make 2#usize [left, right]) := by
  constructor
  · intro k hk
    change Ok k ∈ [left, right] at hk
    simp at hk
    rcases hk with eq | eq
    · subst left
      exact l.1
    · subst right
      exact r.1
  · intro i parent atIndex
    change [left, right][i]? = some (Ok parent) at atIndex
    unfold Bip32.derive at *
    rw [List.foldlM_append, path]
    cases i with
    | zero =>
      have eq : left = Ok parent := Option.some.inj atIndex
      subst left
      simp [List.foldlM_cons, l.2]
    | succ i =>
      cases i with
      | zero =>
        have eq : right = Ok parent := Option.some.inj atIndex
        subst right
        simp [List.foldlM_cons, r.2]
      | succ i => simp at atIndex

/-- All checked raw signatures, in input order, and the exact bytes written. -/
theorem signed_file (laws : Meaning.CurveLaws inst c) (request : SharedSigningRequest)
    (slots : Slots request.review.facts.file request.review.facts.wallet.keys p t inputs
      request.review.account.val)
    (isMaster : Derive.IsMaster request.review.facts.wallet.master master)
    (space : Slice signed.Signature) (out : Slice U8) :
    SharedSigningRequest.sign inst request c space out ⦃ r _ after => match r with
    | Ok j => j.val ≤ after.val.length ∧ ∃ raw signed, SignedPayment p inputs raw signed ∧
        (Meaning.bytes after.val).take j.val = signed.bytes ∧
        List.Forall₂ (fun (input, spent) sig => Checked inst c master t input spent sig)
          (t.inputs.zip inputs) raw
    | Err _ => True ⦄ := by
  have count : request.review.facts.file.transaction.input_count.val = p.inputs.length := by
    rw [slots.encoded.valid.inputMaps]; exact slots.encoded.transaction.input_count
  unfold SharedSigningRequest.sign
  simp only [SharedSigningRequest.input_count, psbt.Psbt.impl.transaction,
    unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  split
  · simp
  step with shared_account_spec laws _ _ isMaster.valid as ⟨r, derived⟩
  rcases r with a | e
  swap
  · question_mark; trivial
  question_mark
  obtain ⟨_, valid, path⟩ := derived
  rw [isMaster.key] at path
  step with Derive.child_spec laws a valid 0#u32 as ⟨left, l⟩
  step with Derive.child_spec laws a valid 1#u32 as ⟨right, rproof⟩
  have cache := private_cache master _ a left right path l rproof
  step as ⟨s, back, hs, _, hb⟩
  have size : s.val.length = p.inputs.length := by
    simp [hs, List.slice, ← count]
    scalar_tac
  unfold make_signatures
  simp only
  step with sign_loop laws slots cache ⟨0#usize, s.len⟩ s size size
    (fun i lt => absurd lt (by simp)) as ⟨r, signedSlots, len, done⟩
  rcases r with u | e
  swap
  · question_mark; trivial
  question_mark
  obtain ⟨raw, checked, sigs, fits⟩ := gather slots signedSlots len done
  step as ⟨written, hw⟩
  have enough : p.inputs.length ≤ space.val.length := by scalar_tac
  have same : written.val = signedSlots.val := by
    rw [hw, hb, count]
    simpa [List.slice, len] using Long.take_setSlice space.val signedSlots.val 0 (by omega)
  step with write_all slots written (by rw [same, len]) raw (by rw [same, sigs])
    (by rw [same]; exact fits) out as ⟨r, after, result⟩
  rcases r with j | e
  · obtain ⟨bound, signed, all, eq⟩ := result
    exact ⟨bound, raw, signed, all, eq, checked⟩
  · trivial

end Proofs.Shared
