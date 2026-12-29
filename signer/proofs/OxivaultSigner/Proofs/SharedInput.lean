import OxivaultSigner.Proofs.SharedPath
import OxivaultSigner.Proofs.SharedScript

/-! # Shared ownership checks against cached public branches -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs shared_review shared_script
open Spec.Shared Meaning.Shared

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}

structure Cached (inst : curve.Curve C) (c : C) (b : Branches)
    (wallet : shared_wallet.SharedWallet) (s : Signer) : Prop where
  fp : Meaning.bytes b.fingerprint.val = s.fingerprint
  account : b.account = wallet.account
  own : b.own = wallet.own
  required : b.required = wallet.descriptor.required
  count : b.count = wallet.descriptor.count
  branch : ∀ change, ∃ a, SharedWallet.branch inst wallet c change = ok a ∧
    Array.index_usize b.keys (UScalar.cast_fromBool .Usize change) = ok a

def HasWitness (m : Spec.Map) (kind : U64) (bytes : List UInt8) : Prop :=
  if kind = keys.INPUT_KEY then m.Has 5 (some bytes)
  else m.Has 1 none ∨ m.Has 1 (some bytes)

theorem checked_key_sound (laws : Meaning.CurveLaws inst c) (b : Branches)
    (wallet : shared_wallet.SharedWallet) (master : Spec.Bip32.PrivateKey) (w : Wallet)
    (s : Signer) (h : Bound wallet master w) (named : w.signers[wallet.own.val]? = some s)
    (cache : Cached inst c b wallet s)
    (map : Slice U8) (kind : U64) (script : Slice U8) (m : Spec.Map)
    (tail : List UInt8) (fits : m.Fits) (encoded : Meaning.bytes map.val = m.bytes ++ tail) :
    checked_key inst c b map kind script ⦃ r => match r with
      | Ok none => Spec.claimsFor s.fingerprint kind.val m = []
      | Ok (some k) => ∃ bytes : List UInt8, bytes.length ≤ 173 ∧ HasWitness m kind bytes ∧
          Meaning.bytes k.tap_script.val = Meaning.bytes script.val ∧
          Spec.Shared.Matches w wallet.own.val wallet.account.val s m kind.val (Meaning.bytes script.val)
            ⟨Meaning.path k.path, Meaning.bytes k.public_key.val, bytes⟩
      | Err _ => True ⦄ := by
  unfold checked_key
  step with find_claim_spec map kind b.fingerprint m tail fits encoded as ⟨r, found⟩
  rw [cache.fp] at found
  rcases r with (_ | cl) | e
  · question_mark; exact found
  swap
  · question_mark
  question_mark
  split
  · simp
  rename_i notTap
  have mine : (Meaning.bytes cl.origin.val).take 4 = s.fingerprint := by
    have mem : claim cl ∈ claimsIn s.fingerprint kind.val m := by rw [found]; simp
    exact beq_iff_eq.mp (List.mem_filter.mp mem).2
  rw [cache.account]
  step with shared_path_spec cl.origin wallet.account h.own.1 as ⟨r, origin⟩
  rcases r with path | e
  swap
  · question_mark
  question_mark
  obtain ⟨a, branch, indexed⟩ := cache.branch path.change
  simp only [lift, Std.bind_ok, indexed, cache.count, cache.required, cache.own]
  rcases a with a | err
  swap
  · question_mark
  question_mark
  obtain ⟨r, made, spec⟩ := comes_back (witness_spec laws wallet master w h path.change path.index)
  unfold SharedWallet.witness_script at made
  rw [branch] at made
  simp only [Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at made
  simp only [SharedWallet.witness, shared_wallet.SharedWallet.threshold,
    descriptor.Descriptor.threshold, Std.bind_ok] at made
  rw [← Std.bind_assoc]
  change (do
    let sl ← core.slice.index.SliceIndexRangeToUsizeSlice.index
      (T := descriptor.ExtendedPublicKey) { «end» := wallet.descriptor.count } a.to_slice
    sorted_children inst c sl wallet.own wallet.descriptor.required path.index) = ok r at made
  rw [made]
  rcases r with ws | e
  swap
  · question_mark
  question_mark
  obtain ⟨bound, meaning, signer, child, atIndex, own, point⟩ := spec
  obtain rfl := Option.some.inj (atIndex.symm.trans named)
  step as ⟨different, compared⟩
  split
  · simp
  rename_i same
  have data : Meaning.bytes ws.own_key.val = Meaning.bytes cl.data.val := by
    by_contra ne
    exact same (compared.mpr (by simpa [Array.val_to_slice] using ne))
  step with witness_program_spec ws bound as ⟨expected, programEq⟩
  step as ⟨diff, comparison⟩
  split
  · simp
  rename_i equal
  have eq : Meaning.bytes expected.val = Meaning.bytes script.val := by
    by_contra ne
    exact equal (comparison.mpr (by simpa [Array.val_to_slice] using ne))
  let bytes := Meaning.bytes (ws.bytes.val.take ws.length.val)
  have result : Spec.Shared.Matches w wallet.own.val wallet.account.val signer m kind.val
      (Meaning.bytes script.val) ⟨Meaning.path path, Meaning.bytes ws.own_key.val, bytes⟩ := by
    refine ⟨congrArg UScalar.val origin.1, origin.2.1, atIndex, ?_, meaning,
      eq.symm.trans programEq, ?_⟩
    · simp [Meaning.path, own, point]
    · rw [mine] at origin
      unfold claimsIn at found
      rw [found]
      simp [claim, notTap, data, origin.2.2.2, sharedOrigin, Meaning.path]
      rfl
  have short : bytes.length ≤ 173 := by simp [bytes, bytes_length]
  let field := if kind = keys.INPUT_KEY then IN_WITNESS_SCRIPT else OUT_WITNESS_SCRIPT
  have sel : (if kind = keys.INPUT_KEY then ok IN_WITNESS_SCRIPT else ok OUT_WITNESS_SCRIPT)
      = ok field := by unfold field; split <;> rfl
  rw [sel, Std.bind_ok]
  step with find_spec map field m tail fits encoded as ⟨r, has⟩
  rcases r with (_ | value) | e
  · question_mark
    split
    · simp
    rename_i output
    simp only [WP.spec_ok]
    exact ⟨bytes, short, by rw [HasWitness, ite_eq_right output]; left
                            simpa [field, output, OUT_WITNESS_SCRIPT] using has, eq, result⟩
  swap
  · question_mark
  question_mark
  unfold WitnessScript.impl.bytes
  step as ⟨sl, hs⟩
  step as ⟨diff, cmp⟩
  split
  · simp
  rename_i sameBytes
  have contents : Meaning.bytes value.val = bytes := by
    have e : Meaning.bytes value.val = Meaning.bytes sl.val := by
      by_contra ne
      exact sameBytes (cmp.mpr ne)
    simpa [hs, Array.val_to_slice, List.slice, bytes] using e
  simp only [WP.spec_ok]
  refine ⟨bytes, short, ?_, eq, result⟩
  simp only [Option.map_some, contents] at has
  unfold HasWitness
  split
  · rename_i input
    simpa [field, input, IN_WITNESS_SCRIPT] using has
  · rename_i output
    right
    simpa [field, output, OUT_WITNESS_SCRIPT] using has

private theorem room_loop (reader : wire.Reader) (count : Usize) (m : Spec.Map) (tail : List UInt8)
    (f : Fields m) (h : left reader = m.bytes ++ tail) (small : count.val < Spec.maxFields) :
    psbt.check_signature_room_loop reader count ⦃ r => match r with
      | Ok _ => count.val + m.length < Spec.maxFields
      | Err _ => Spec.maxFields ≤ count.val + m.length ⦄ := by
  have max : psbt.MAX_FIELDS.val = Spec.maxFields := by simp [psbt.MAX_FIELDS, Spec.maxFields]
  have few : Spec.maxFields < 1000 := by simp [Spec.maxFields]
  unfold psbt.check_signature_room_loop
  step with next_pair_spec reader m tail f h as ⟨r, r1, h1⟩
  rcases h1 with ⟨rfl, rfl, -⟩ | ⟨p, m', rfl, rfl, _, f', h1⟩
  · question_mark; exact small
  question_mark
  step as ⟨n, hn⟩
  simp only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm count.val m'.length, ← hn]
  split
  · rename_i done
    simp only [WP.spec_ok, done, max]
    omega
  · rename_i space
    have ne : n.val ≠ psbt.MAX_FIELDS.val := fun eq => space (UScalar.eq_of_val_eq eq)
    exact room_loop r1 n m' tail f' h1 (by omega)
termination_by m.length

theorem signature_room (map : Slice U8) (m : Spec.Map) (tail : List UInt8)
    (f : m.Fits) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    psbt.check_signature_room map ⦃ r => match r with
      | Ok _ => m.length < Spec.maxFields
      | Err _ => Spec.maxFields ≤ m.length ⦄ := by
  unfold psbt.check_signature_room
  step as ⟨reader, hr⟩
  apply WP.spec_mono (room_loop reader 0#usize m tail f.1 (hr.trans h) (by simp [Spec.maxFields]))
  rintro (u | e) h <;> simpa using h

/-- A returned input slot is bound to the full funding transaction, exact script, own
public child and approved account. A signature field still fits in this input map. -/
theorem checked_input_sound (laws : Meaning.CurveLaws inst c) (b : Branches)
    (wallet : shared_wallet.SharedWallet) (master : Spec.Bip32.PrivateKey) (w : Wallet)
    (s : Signer) (h : Bound wallet master w) (named : w.signers[wallet.own.val]? = some s)
    (cache : Cached inst c b wallet s)
    (file : psbt.Psbt) (i : Usize) (p : Spec.Psbt) (t : Spec.Transaction)
    (fileIs : IsFile file p t) (m : Spec.Map) (input : Spec.Input)
    (atMap : p.inputs[i.val]? = some m) (atInput : t.inputs[i.val]? = some input) :
    checked_input inst c file b i ⦃ r => match r with
      | Ok (k, amount) => m.length < Spec.maxFields ∧
          ∃ bytes : List UInt8, bytes.length ≤ 173 ∧
          SpendsShared w wallet.own.val wallet.account.val s m input
            ⟨amount.val, Meaning.bytes k.tap_script.val⟩
            ⟨Meaning.path k.path, Meaning.bytes k.public_key.val, bytes⟩
      | Err _ => True ⦄ := by
  unfold checked_input
  step with input_map_spec file i p t fileIs as ⟨r, contents⟩
  rcases r with map | e
  swap
  · question_mark
  question_mark
  obtain ⟨actual, tail, eq, fits, encoded⟩ := contents
  obtain rfl := Option.some.inj (eq.symm.trans atMap)
  step with signature_room map actual tail fits encoded as ⟨r, room⟩
  rcases r with u | e
  swap
  · question_mark
  question_mark
  step with shared_funding_spec file i p t fileIs actual input atMap atInput as ⟨r, funded⟩
  rcases r with spent | e
  swap
  · question_mark
  question_mark
  step with find_spec map _ actual tail fits encoded as ⟨r, found⟩
  rcases r with field | e
  swap
  · question_mark
  question_mark
  step with check_sighash_type_spec field _ as ⟨r, sighash⟩
  rcases r with u | e
  swap
  · question_mark
  question_mark
  step with checked_key_sound laws b wallet master w s h named cache map _ spent.script
    actual tail fits encoded as ⟨r, key⟩
  rcases r with (_ | k) | e
  · question_mark
  swap
  · question_mark
  question_mark
  obtain ⟨bytes, short, witness, same, matchesKey⟩ := key
  rw [same]
  refine ⟨room, bytes, short, funded.2, funded.1, ?_, ?_, ?_⟩
  · simpa [Spec.inSighashType, Spec.sighashAll, digest.SIGHASH_ALL] using
      (repeats_iff found _).mpr sighash
  · simpa [HasWitness] using witness
  · simpa [keys.INPUT_KEY, Spec.inBip32Derivation] using matchesKey

end Proofs.Shared
