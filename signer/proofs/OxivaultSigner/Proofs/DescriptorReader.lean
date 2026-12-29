
import OxivaultSigner.Proofs.DescriptorForm

/-! # Refinement of the complete descriptor reader -/

open Aeneas Aeneas.Std Result core_rs
open core.result.Result (Ok Err)
open Meaning Meaning.Shared Spec.Shared

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}

private theorem ne_check (a b : Slice U8) :
    core.cmp.PartialEq.ne.trait_default
      (core_rs.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b ⦃ r =>
      r = true ↔ bytes a.val ≠ bytes b.val ⦄ := slice_ne_spec a b

private theorem whole (d : Array U8 8#usize) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) d () ⦃ a => a.val = d.val ⦄ := by
  change ok d.to_slice ⦃ a => a.val = d.val ⦄
  simp [WP.spec_ok]

private def finish (t : Slice U8) (m : U32) (a : Signers) (count j : Usize) :
    Result (core.result.Result descriptor.Descriptor refusal.Refusal) := do
  let bad := ok (Err refusal.Refusal.DescriptorForm)
  if j > t.len then bad else
    let n ← t.len - j
    if n != 2#usize then bad else
      let b ← t.index_usize j
      if b != 41#u8 then bad else
        let k ← j + 1#usize
        let b' ← t.index_usize k
        if b' != 41#u8 then bad else
          if count < UScalar.cast .Usize m then ok (Err refusal.Refusal.DescriptorThreshold) else
            ok (Ok ⟨UScalar.cast .U8 m, count, a, t⟩)

private def bodyResult (inst : curve.Curve C) (c : C) (t : Slice U8) (m : U32) (i : Usize) :
    Result (core.result.Result descriptor.Descriptor refusal.Refusal) := do
  let bad := ok (Err refusal.Refusal.DescriptorThreshold)
  if m < 2#u32 then bad else
    if m > UScalar.cast .U32 descriptor.MAX_SIGNERS then bad else
      let r ← descriptor.read_list inst c t i
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => finish t m val.1 val.2.1 val.2.2
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual descriptor.Descriptor
          (core.convert.FromSame refusal.Refusal) residual

private theorem five : (UScalar.cast .U32 descriptor.MAX_SIGNERS).val = 5 := by
  simp [descriptor.MAX_SIGNERS]

private theorem required_val (m : U32) (h : m.val ≤ 5) :
    (UScalar.cast .U8 m).val = m.val := by scalar_tac

private theorem count_val (m : U32) (_h : m.val ≤ 5) :
    (UScalar.cast .Usize m).val = m.val := by scalar_tac

set_option maxHeartbeats 1000000 in
private theorem read_sound (laws : CurveLaws inst c) (text : Slice U8) :
    descriptor.Descriptor.read inst c text ⦃ r => match r with
    | Ok d => ∃ w, Spec.Shared.read (bytes text.val) = some w ∧ Represents d w
    | Err _ => True ⦄ := by
  unfold descriptor.Descriptor.read
  dsimp only
  split
  · simp
  rename_i large
  have le : 9 ≤ text.val.length := Nat.le_of_not_gt large
  step as ⟨n, hn⟩
  step as ⟨t, check, ht, hc, before, after⟩
  step with checksum_spec t as ⟨o, sum⟩
  rcases o with _ | hash
  · simp
  have nine : check.val.length = 9 := by rw [after, List.length_drop]; scalar_tac
  simp only
  step as ⟨ch, hch⟩
  split
  · simp
  rename_i tag
  have same : ch = 35#u8 := UScalar.eq_of_val_eq (by simpa using tag)
  step with whole hash as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with ne_check a b as ⟨diff, cmp⟩
  split
  · simp
  rename_i matchesSum
  have hashEq : bytes a.val = bytes b.val := by
    by_contra ne
    exact matchesSum (cmp.mpr ne)
  have body : (bytes text.val).take ((bytes text.val).length - 9) = bytes t.val := by
    simp [bytes, before, hn, List.map_take]
  have checkEq : (bytes text.val).drop (bytes t.val).length = 35 :: bytes hash.val := by
    have length : (bytes t.val).length = n.val := by rw [bytes_length]; exact ht
    rw [ha, hb] at hashEq
    rw [length, bytes, ← List.map_drop, ← after, hashEq]
    have shape := List.drop_eq_getElem_cons (l := check.val) (i := 0) (by omega)
    rw [List.drop_zero] at shape
    conv => lhs; rw [shape, List.map_cons, ← hch, same]
    rfl
  simp only [lift, Std.bind_ok]
  step with expect_spec t 0#usize _ (by simp) as ⟨r, pre⟩
  rcases r with p | e
  swap
  · question_mark
  question_mark
  obtain ⟨first, inside, initial⟩ := pre
  change p.val = 16 at first
  change (bytes t.val).drop 0 = opening ++ (bytes t.val).drop p.val at initial
  step with number_spec t p as ⟨r, parsed⟩
  rcases r with ⟨m,i⟩ | e
  swap
  · question_mark
  question_mark
  obtain ⟨decimalEq, pos, _, _⟩ := parsed
  let ds := ((bytes t.val).drop p.val).takeWhile decimalDigit
  have fields : (bytes t.val).drop p.val = ds ++ (bytes t.val).drop i.val := by
    rw [pos, ← List.drop_drop]
    obtain ⟨xs, h⟩ : ds <+: (bytes t.val).drop p.val := List.takeWhile_prefix _
    change _ = ds ++ List.drop ds.length _
    rw [← h, List.drop_left]
  have start : i.val ≤ t.val.length := by
    have length := congrArg List.length fields
    simp only [List.length_append, List.length_drop, bytes_length] at length
    change i.val = p.val + ds.length at pos
    omega
  conv => lhs; change bodyResult inst c t m i
  unfold bodyResult
  dsimp only
  split
  · simp
  rename_i lo
  split
  · simp
  rename_i hi
  step with list_sound laws t i start as ⟨r, items⟩
  rcases r with ⟨keys,count,j⟩ | e
  swap
  · question_mark
  question_mark
  obtain ⟨tokens, ss, every, stored, rest, fits⟩ := items
  unfold finish
  dsimp only
  split
  · simp
  step as ⟨remaining, left⟩
  split
  · simp
  rename_i two
  have exactLen : remaining.val = 2 := by simpa using two
  step as ⟨close, hc1⟩
  split
  · simp
  rename_i last1
  step as ⟨next, hnxt⟩
  step as ⟨close', hc2⟩
  split
  · simp
  rename_i last2
  split
  · simp
  rename_i enough
  have lastTag : close = 41#u8 := UScalar.eq_of_val_eq (by simpa using last1)
  have lastTag' : close' = 41#u8 := UScalar.eq_of_val_eq (by simpa using last2)
  have width : t.val.length - j.val = 2 := left.symm.trans exactLen
  have endText : (bytes t.val).drop j.val = [41,41] := by
    rw [bytes, ← List.map_drop, List.drop_eq_getElem_cons (by omega : j.val < t.val.length),
      List.map_cons, ← hc1, lastTag, ← hnxt,
      List.drop_eq_getElem_cons (by omega : next.val < t.val.length), List.map_cons, ← hc2,
      lastTag', List.drop_eq_nil_of_le (by omega)]
    rfl
  have hi' : m.val ≤ 5 := by
    rw [← five]; exact Nat.le_of_not_gt hi
  have lo' : 2 ≤ m.val := Nat.le_of_not_gt lo
  have covered : m.val ≤ ss.length := by
    rw [← stored.length, ← count_val m hi']
    exact Nat.le_of_not_gt enough
  have few := stored.small
  rw [stored.length] at few
  have parsedWallet : Spec.Shared.read (bytes text.val) = some (⟨m.val, ss⟩ : Wallet) := by
    apply read_of_form
    unfold Form
    rw [body]
    refine ⟨by rwa [bytes_length], ⟨_, sum.symm, checkEq⟩, ds, tokens, ?_,
      decimalEq, every, lo', covered, few, stored.unique⟩
    rw [List.drop_zero] at initial
    rw [endText] at rest
    rw [initial, fields, rest, List.append_assoc, List.append_assoc]
  simp only [WP.spec_ok]
  exact ⟨_, parsedWallet, represents_list _ _ (read_valid parsedWallet).1 (required_val m hi') stored⟩

private theorem finish_complete (t : Slice U8) (m : U32) (a : Signers) (count j : Usize)
    (ending : (bytes t.val).drop j.val = [41,41]) (lo : m.val ≤ count.val) (hi : count.val ≤ 5) :
    finish t m a count j ⦃ r => ∃ d, r = Ok d ⦄ := by
  have length := congrArg List.length ending
  simp [bytes_length] at length
  have width : t.val.length = j.val + 2 := by omega
  unfold finish
  dsimp only
  split
  · exfalso; scalar_tac
  step as ⟨remaining, hr⟩
  have two : remaining = 2#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simp only [two, bne_self_eq_false, Bool.false_eq_true, ite_false]
  step as ⟨x, hx⟩
  rw [bytes, ← List.map_drop, List.drop_eq_getElem_cons (by omega : j.val < t.val.length),
    List.map_cons, ← hx] at ending
  obtain ⟨tag, ending⟩ := List.cons.inj ending
  have same : x = 41#u8 := byte_injective tag
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
  step as ⟨k, hk⟩
  step as ⟨y, hy⟩
  rw [← hk, List.drop_eq_getElem_cons (by omega : k.val < t.val.length), List.map_cons, ← hy] at ending
  have same' : y = 41#u8 := byte_injective (List.cons.inj ending).1
  have enough : ¬ count < UScalar.cast .Usize m := by
    rw [UScalar.lt_equiv, count_val m (by omega)]; omega
  simp [same', enough]

private theorem body_complete (laws : CurveLaws inst c) (t : Slice U8) (m : U32) (i : Usize)
    (tokens : List (List UInt8)) (ss : List Signer) (parsed : tokens.mapM parseSigner = some ss)
    (input : (bytes t.val).drop i.val = joined tokens ++ [41,41])
    (lo : 2 ≤ m.val) (hi : m.val ≤ ss.length)
    (few : ss.length ≤ 5) (unique : (points ss).Nodup) :
    bodyResult inst c t m i ⦃ r => ∃ d, r = Ok d ⦄ := by
  have lo' : ¬ m < 2#u32 := Nat.not_lt.mpr lo
  have hi' : ¬ m > UScalar.cast .U32 descriptor.MAX_SIGNERS :=
    Nat.not_lt.mpr (show m.val ≤ (UScalar.cast .U32 descriptor.MAX_SIGNERS).val by rw [five]; omega)
  unfold bodyResult
  simp only [lo', hi', ite_false]
  obtain ⟨r, read, a, count, j, rfl, size, ending⟩ :=
    comes_back (list_complete laws t i tokens ss parsed input few unique)
  rw [read]
  question_mark
  exact finish_complete _ _ _ _ _ ending (by omega) (by omega)

private theorem digits_before (digits : List UInt8) (m : Nat) (tokens : List (List UInt8))
    (dec : decimal digits = some m) :
    ((digits ++ joined tokens) ++ [41,41]).takeWhile decimalDigit = digits := by
  rw [List.append_assoc, List.takeWhile_append_of_pos (decimal_valid dec).1]
  cases tokens <;> exact List.append_nil _

set_option maxHeartbeats 1000000 in
private theorem read_complete (laws : CurveLaws inst c) (text : Slice U8) (w : Wallet)
    (parsed : Spec.Shared.read (bytes text.val) = some w) :
    descriptor.Descriptor.read inst c text ⦃ r => ∃ d, r = Ok d ⦄ := by
  obtain ⟨le, ⟨checkSum, sum, trailing⟩, digits, tokens, shape, dec, entries, lo, hi, few, unique⟩ :=
    form_of_read _ _ parsed
  have large : ¬ text.len < 9#usize := Nat.not_lt.mpr (by rwa [bytes_length] at le)
  unfold descriptor.Descriptor.read
  dsimp only
  rw [ite_eq_right large]
  step as ⟨n, hn⟩
  step as ⟨t, check, ht, hc, before, after⟩
  have body : (bytes text.val).take ((bytes text.val).length - 9) = bytes t.val := by
    simp [bytes, before, hn, List.map_take]
  rw [body] at sum trailing shape
  have length : (bytes t.val).length = n.val := by rw [bytes_length]; exact ht
  rw [length, bytes, ← List.map_drop, ← after] at trailing
  step with checksum_spec t as ⟨o, actual⟩
  rw [sum] at actual
  rcases o with _ | hash
  · contradiction
  have nine : check.val.length = 9 := by
    rw [bytes_length] at le
    change n.val = text.val.length - 9 at hn
    rw [after, List.length_drop, hn]; omega
  simp only
  step as ⟨ch, hch⟩
  have shapeCheck := List.drop_eq_getElem_cons (l := check.val) (i := 0) (by omega)
  rw [List.drop_zero] at shapeCheck
  rw [shapeCheck, List.map_cons, ← hch] at trailing
  obtain ⟨tag, ends⟩ := List.cons.inj trailing
  have same : ch = 35#u8 := byte_injective tag
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
  step with whole hash as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with ne_check a b as ⟨diff, cmp⟩
  have no : ¬diff = true := by
    rw [cmp, not_not, ha, hb, show bytes hash.val = checkSum from Option.some.inj actual]
    exact ends.symm
  simp only [no, Bool.false_eq_true, ite_false, lift, Std.bind_ok]
  step with expect_spec t 0#usize _ (by simp) as ⟨r, pre⟩
  rcases r with p | e
  swap
  · rw [List.append_assoc] at shape
    exact False.elim (pre _ shape)
  question_mark
  obtain ⟨first, inside, initial⟩ := pre
  change (bytes t.val).drop 0 = opening ++ (bytes t.val).drop p.val at initial
  rw [List.drop_zero] at initial
  rw [List.append_assoc] at shape
  have tail := List.append_cancel_left (initial.symm.trans shape)
  step with number_spec t p as ⟨r, number⟩
  rw [tail, digits_before _ _ _ dec, dec] at number
  rcases r with ⟨m, i⟩ | e
  swap
  · contradiction
  question_mark
  obtain ⟨eq, pos, _, _⟩ := number
  have start : (bytes t.val).drop i.val = joined tokens ++ [41,41] := by
    rw [pos, ← List.drop_drop, tail, List.append_assoc, List.drop_left]
  rw [Option.some.inj eq] at lo hi
  exact body_complete laws t m i tokens w.signers entries start lo hi few unique

/-- Every slice returns. The successful value represents the unique grammar result, and
a refused slice has no meaning under the shared-wallet grammar. -/
theorem descriptor_spec (laws : CurveLaws inst c) (text : Slice U8) :
    descriptor.Descriptor.read inst c text ⦃ r => match r with
    | Ok d => ∃ w, Spec.Shared.read (bytes text.val) = some w ∧ Represents d w
    | Err _ => Spec.Shared.read (bytes text.val) = none ⦄ := by
  obtain ⟨r, read, result⟩ := comes_back (read_sound laws text)
  rw [read]
  rcases r with d | e
  · simp only [WP.spec_ok]; exact result
  simp only [WP.spec_ok]
  cases parsed : Spec.Shared.read (bytes text.val) with
  | none => rfl
  | some w =>
    obtain ⟨r, same, d, rfl⟩ := comes_back (read_complete laws text w parsed)
    cases Result.ok_injective (read.symm.trans same)

end Proofs.Shared
