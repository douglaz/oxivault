import OxivaultSigner.Proofs.Fields

/-!
# The transaction to sign, read in place
-/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader unsigned.UnsignedTransaction)

namespace Proofs

open Spec

theorem unique_unsigned : Unique Unsigned Input.bytes :=
  fun a b r s ha hb => unique_input a b r s ha.1 hb.1

/-- The number of inputs or outputs, which has a limit. -/
@[step]
theorem read_count_spec (reader : wire.Reader) (limit : Usize) (reason : refusal.Refusal) :
    core_rs.unsigned.read_count reader limit reason ⦃ r after =>
      Reads (· ≤ limit.val) compactSize (·.val) reader r after ⦄ := by
  unfold core_rs.unsigned.read_count
  have := usize_fits_u64 limit
  step as ⟨ r, r1, h ⟩
  rcases r with count | e
  · question_mark
    obtain ⟨ g, h ⟩ := h
    step with UScalar.cast_inBounds_spec as ⟨ l, hl ⟩
    split
    · question_mark
      intro n tail hn e
      have := (unique_compactSize _ _ _ _ g (by scalar_tac) (h.symm.trans e)).1
      scalar_tac
    · step with UScalar.cast_inBounds_spec as ⟨ n, hn ⟩
      exact ⟨ by scalar_tac, by simp only [hn]; exact h ⟩
  · question_mark
    intro n tail hn e
    exact h n tail (by scalar_tac) e

@[step]
theorem skip_unsigned_inputs_loop_spec (iter : core.ops.range.Range Usize) (reader : wire.Reader) :
    core_rs.unsigned.skip_unsigned_inputs_loop iter reader ⦃ r after =>
      Skips (Many Unsigned (iter.end.val - iter.start.val)) (·.flatMap Input.bytes)
        reader r after ⦄ := by
  unfold core_rs.unsigned.skip_unsigned_inputs_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · obtain ⟨ n, hn ⟩ : ∃ n, iter.end.val - iter.start.val = n + 1 := ⟨ _, (by omega :
      _ = (iter.end.val - iter.start.val - 1) + 1) ⟩
    have hn' : iter'.end.val - iter'.start.val = n := by rw [he, hs]; omega
    simp only
    rw [hn]
    step as ⟨ r, r1, h1 ⟩
    rcases r with ⟨ i, script ⟩ | e
    · question_mark
      obtain ⟨ g1, h1 ⟩ := h1
      step as ⟨ empty, h_empty ⟩
      split
      · have hs : (inputWithScript (i, script)).script = [] := by
          simp_all [inputWithScript, Meaning.bytes]
        step as ⟨ r, r2, h2 ⟩
        rw [hn'] at h2
        rcases r with u | e
        · obtain ⟨ l, ⟨ hl, gl ⟩, h2 ⟩ := h2
          refine ⟨ _ :: l, ⟨ by simp [hl], by simpa using ⟨ ⟨ g1, hs ⟩, gl ⟩ ⟩, ?_ ⟩
          simp only [h1, h2, List.flatMap_cons, List.append_assoc]
        · exact fail_later unique_unsigned ⟨ g1, hs ⟩ h1 h2
      · question_mark
        apply fail_first
        rintro a tail ⟨ f, fs ⟩ e
        obtain ⟨ rfl, - ⟩ := unique_input _ _ _ _ g1 f (h1.symm.trans e)
        simp_all [inputWithScript, Meaning.bytes]
    · question_mark
      exact fail_first fun a tail f => h1 a tail f.1
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ [], ⟨ by simp; omega, by simp ⟩, by simp ⟩
termination_by iter.end.val - iter.start.val
decreasing_by simp_all

@[step]
theorem skip_unsigned_inputs_spec (reader : wire.Reader) (count : Usize) :
    core_rs.unsigned.skip_unsigned_inputs reader count ⦃ r after =>
      Skips (Many Unsigned count.val) (·.flatMap Input.bytes) reader r after ⦄ := by
  have h := skip_unsigned_inputs_loop_spec { start := 0#usize, «end» := count } reader
  simpa [core_rs.unsigned.skip_unsigned_inputs] using h

/-- A list of rows, read either from the unsigned transaction or from one map per row. -/
def Rows {α : Type} (maps : Bool) (s : Slice U8) (rows : List α)
    (write : α → List UInt8) (read : Map → Option α) : Prop :=
  if maps then ∃ ms : List Map, Meaning.bytes s.val = ms.flatMap Map.bytes ∧
    (∀ m ∈ ms, SmallMap m) ∧ List.Forall₂ (fun m a => read m = some a) ms rows
  else Meaning.bytes s.val = rows.flatMap write

/-- What a transaction read in place stands for. -/
structure Stands (r : unsigned.UnsignedTransaction) (t : Spec.Transaction) : Prop where
  version : r.version.val = t.version
  input_count : r.input_count.val = t.inputs.length
  inputs : Rows r.maps r.inputs t.inputs Input.bytes Spec.V2.input
  output_count : r.output_count.val = t.outputs.length
  outputs : Rows r.maps r.outputs t.outputs Output.bytes Spec.V2.output
  lock_time : r.lock_time.val = t.lockTime
  fits : t.Fits
  unsigned : t.Unsigned

@[step]
theorem unsigned_parse_spec (bytes : Slice U8) :
    core_rs.unsigned.UnsignedTransaction.parse bytes ⦃ r =>
      match r with
      | .Ok r => ∃ t, Stands r t ∧ t.bytes = Meaning.bytes bytes.val
      | .Err _ => ∀ t : Spec.Transaction, t.Fits → t.Unsigned → t.bytes ≠ Meaning.bytes bytes.val ⦄ := by
  unfold core_rs.unsigned.UnsignedTransaction.parse
  step as ⟨ r0, h0 ⟩
  rw [← h0]
  have hmi := max_inputs
  have hmo := max_outputs
  -- `known` follows the reader: what is left of any transaction that the bytes could be.
  have known : ∀ t : Spec.Transaction, t.Fits → t.Unsigned → t.bytes = left r0 →
      left r0 = littleEndian 4 t.version ++ (compactSize t.inputs.length ++
        (t.inputs.flatMap Input.bytes ++ (compactSize t.outputs.length ++
        (t.outputs.flatMap Output.bytes ++ littleEndian 4 t.lockTime)))) := by
    intro t _ _ e
    simp only [← e, Transaction.bytes, List.append_assoc]
  step as ⟨ r, r1, h1 ⟩
  rcases r with version | e
  swap
  · question_mark
    exact fun t f u e => h1 _ _ f.1 (known t f u e)
  question_mark
  obtain ⟨ g1, h1 ⟩ := h1
  replace known := fun (t : Spec.Transaction) (f : t.Fits) (u : t.Unsigned) (e : t.bytes = left r0) =>
    (unique_littleEndian 4 _ _ _ _ g1 f.1 (h1.symm.trans (known t f u e))).2
  step as ⟨ r, r2, h2 ⟩
  rw [hmi] at h2
  rcases r with ni | e
  swap
  · question_mark
    exact fun t f u e => h2 _ _ u.2.1 (known t f u e)
  question_mark
  obtain ⟨ g2, h2 ⟩ := h2
  have small : ∀ n, n ≤ 64 → n < 2 ^ 64 := by omega
  replace known := fun (t : Spec.Transaction) (f : t.Fits) (u : t.Unsigned) (e : t.bytes = left r0) =>
    unique_compactSize _ _ _ _ (small _ g2) (small _ u.2.1) (h2.symm.trans (known t f u e))
  split
  · rename_i h
    question_mark
    intro t f u e
    have := (known t f u e).1
    exact f.2.2.1 (List.length_eq_zero_iff.mp (by simp_all))
  rename_i nonzero
  step as ⟨ start, h_start ⟩
  step as ⟨ r, r3, h3 ⟩
  rcases r with done | e
  swap
  · question_mark
    exact fun t f u e => h3 _ _ ⟨ (known t f u e).1.symm, fun i hi => ⟨ f.2.2.2.2.2.1 i hi, u.1 i hi ⟩ ⟩
      (known t f u e).2
  question_mark
  obtain ⟨ is, ⟨ n3, g3 ⟩, h3 ⟩ := h3
  replace known := fun (t : Spec.Transaction) (f : t.Fits) (u : t.Unsigned) (e : t.bytes = left r0) => unique_many unique_unsigned _ _ _ _ _ ⟨ n3, g3 ⟩
    ⟨ (known t f u e).1.symm, fun i hi => ⟨ f.2.2.2.2.2.1 i hi, u.1 i hi ⟩ ⟩
    (h3.symm.trans (known t f u e).2)
  step with since_spec r3 start _ (h_start.trans h3) as ⟨ inputs, h_inputs ⟩
  step as ⟨ r, r4, h4 ⟩
  rw [hmo] at h4
  rcases r with no | e
  swap
  · question_mark
    exact fun t f u e => h4 _ _ u.2.2 (known t f u e).2
  question_mark
  obtain ⟨ g4, h4 ⟩ := h4
  replace known := fun (t : Spec.Transaction) (f : t.Fits) (u : t.Unsigned) (e : t.bytes = left r0) => And.intro (known t f u e).1
    (unique_compactSize _ _ _ _ (small _ g4) (small _ u.2.2) (h4.symm.trans (known t f u e).2))
  step as ⟨ start', h_start' ⟩
  step with UScalar.cast_inBounds_spec as ⟨ n, hn ⟩
  · exact usize_fits_u64 _
  step as ⟨ r, r5, h5 ⟩
  rw [hn] at h5
  rcases r with done | e
  swap
  · question_mark
    exact fun t f u e => h5 _ _ ⟨ (known t f u e).2.1.symm, f.2.2.2.2.2.2 ⟩ (known t f u e).2.2
  question_mark
  obtain ⟨ os, ⟨ n5, g5 ⟩, h5 ⟩ := h5
  replace known := fun (t : Spec.Transaction) (f : t.Fits) (u : t.Unsigned) (e : t.bytes = left r0) => unique_many unique_output _ _ _ _ _ ⟨ n5, g5 ⟩
    ⟨ (known t f u e).2.1.symm, f.2.2.2.2.2.2 ⟩ (h5.symm.trans (known t f u e).2.2)
  step with since_spec r5 start' _ (h_start'.trans h5) as ⟨ outputs, h_outputs ⟩
  step as ⟨ r, r6, h6 ⟩
  rcases r with lock | e
  swap
  · question_mark
    exact fun t f u e => h6 _ [] f.2.1 (by rw [List.append_nil]; exact (known t f u e).2)
  question_mark
  obtain ⟨ g6, h6 ⟩ := h6
  step as ⟨ r, h7 ⟩
  rcases r with done | e
  swap
  · question_mark
    intro t f u e
    have e := (known t f u e).2
    rw [← List.append_nil (littleEndian 4 t.lockTime)] at e
    exact h7 (unique_littleEndian 4 _ _ _ _ g6 f.2.1 (h6.symm.trans e)).2
  question_mark
  refine ⟨ ⟨ version.val, is, os, lock.val ⟩, ⟨ rfl, n3.symm, h_inputs, n5.symm, h_outputs, rfl,
    ⟨ g1, g6, ?_, ?_, ?_, fun i hi => (g3 i hi).1, g5 ⟩, ⟨ fun i hi => (g3 i hi).2, ?_, ?_ ⟩ ⟩, ?_ ⟩
  · rintro rfl
    exact nonzero (UScalar.eq_of_val_eq (by simpa using n3.symm))
  · show is.length < _; rw [n3]; exact small _ g2
  · show os.length < _; rw [n5]; exact small _ g4
  · show is.length ≤ _; rw [n3]; exact g2
  · show os.length ≤ _; rw [n5]; exact g4
  · simp only [Transaction.bytes, n3, n5, h1, h2, h3, h4, h5, h6, h7, List.append_assoc,
      List.append_nil]

@[step]
theorem input_spec (self : unsigned.UnsignedTransaction) (i : Usize) (t : Spec.Transaction)
    (h : Stands self t) :
    core_rs.unsigned.UnsignedTransaction.input self i ⦃ r =>
      match r with
      | .Ok input => t.inputs[i.val]? = some (Meaning.input input)
      | .Err _ => t.inputs.length ≤ i.val ⦄ := by
  unfold core_rs.unsigned.UnsignedTransaction.input
  have := h.input_count
  split
  · simp only [WP.spec_ok]; scalar_tac
  have lt : i.val < t.inputs.length := by scalar_tac
  have rows := h.inputs
  unfold Rows at rows
  split
  · rename_i mapped
    rw [if_pos mapped] at rows
    obtain ⟨ms, eq, small, rel⟩ := rows
    have at_i : i.val < ms.length := by rw [rel.length_eq]; exact lt
    have meaning := (List.forall₂_iff_get.mp rel).2 i.val at_i lt
    simp only [List.get_eq_getElem] at meaning
    step with skip_maps_spec self.inputs i ms small eq at_i as ⟨r, s, tail, hr, fit, e⟩
    subst hr
    question_mark
    apply WP.spec_mono (Proofs.V2.input s _ tail fit e)
    rintro (v | error) hv <;> rw [hv] at meaning
    · rw [List.getElem?_eq_getElem lt]
      exact meaning.symm
    · contradiction
  rename_i raw
  rw [if_neg raw] at rows
  have g : ∀ a ∈ t.inputs, Unsigned a := fun a ha => ⟨ h.fits.2.2.2.2.2.1 a ha, h.unsigned.1 a ha ⟩
  obtain ⟨ before, behind, e, gb, ga, known ⟩ := known_at unique_unsigned g lt
  have g' : ∀ a ∈ t.inputs, a.Fits := h.fits.2.2.2.2.2.1
  obtain ⟨ before, behind, e, gb, ga', known ⟩ := known_at unique_input g' lt
  step as ⟨ r0, h0 ⟩
  rw [rows] at h0
  step with UScalar.cast_inBounds_spec as ⟨ n, hn ⟩
  · exact usize_fits_u64 _
  step as ⟨ r, r1, h1 ⟩
  rw [hn] at h1
  rcases r with done | err
  swap
  · exact absurd (h0.trans e) (h1 _ _ gb)
  question_mark
  obtain ⟨ l, gl, h1 ⟩ := h1
  have h1' := known l _ gl (h0.symm.trans h1)
  step as ⟨ r, r2, h2 ⟩
  rcases r with ⟨ input, script ⟩ | err
  swap
  · exact absurd h1' (h2 _ _ ga')
  question_mark
  obtain ⟨ g2, h2 ⟩ := h2
  have same := (unique_input _ _ _ _ g2 ga' (h2.symm.trans h1')).1
  rw [List.getElem?_eq_getElem lt, ← same]
  have := ga.2
  rw [← same] at this
  simp only [inputWithScript] at this
  simp [inputWithScript, Meaning.input, this]

@[step]
theorem output_spec (self : unsigned.UnsignedTransaction) (i : Usize) (t : Spec.Transaction)
    (h : Stands self t) :
    core_rs.unsigned.UnsignedTransaction.output self i ⦃ r =>
      match r with
      | .Ok output => t.outputs[i.val]? = some (Meaning.output output)
      | .Err _ => t.outputs.length ≤ i.val ⦄ := by
  unfold core_rs.unsigned.UnsignedTransaction.output
  have := h.output_count
  split
  · simp only [WP.spec_ok]; scalar_tac
  have lt : i.val < t.outputs.length := by scalar_tac
  have rows := h.outputs
  unfold Rows at rows
  split
  · rename_i mapped
    rw [if_pos mapped] at rows
    obtain ⟨ms, eq, small, rel⟩ := rows
    have at_i : i.val < ms.length := by rw [rel.length_eq]; exact lt
    have meaning := (List.forall₂_iff_get.mp rel).2 i.val at_i lt
    simp only [List.get_eq_getElem] at meaning
    step with skip_maps_spec self.outputs i ms small eq at_i as ⟨r, s, tail, hr, fit, e⟩
    subst hr
    question_mark
    apply WP.spec_mono (Proofs.V2.output s _ tail fit e)
    rintro (v | error) hv <;> rw [hv] at meaning
    · rw [List.getElem?_eq_getElem lt]
      exact meaning.symm
    · contradiction
  rename_i raw
  rw [if_neg raw] at rows
  have g : ∀ a ∈ t.outputs, a.Fits := h.fits.2.2.2.2.2.2
  obtain ⟨ before, behind, e, gb, ga, known ⟩ := known_at unique_output g lt
  step as ⟨ r0, h0 ⟩
  rw [rows] at h0
  step with UScalar.cast_inBounds_spec as ⟨ n, hn ⟩
  · exact usize_fits_u64 _
  step as ⟨ r, r1, h1 ⟩
  rw [hn] at h1
  rcases r with done | err
  swap
  · exact absurd (h0.trans e) (h1 _ _ gb)
  question_mark
  obtain ⟨ l, gl, h1 ⟩ := h1
  have h1' := known l _ gl (h0.symm.trans h1)
  step as ⟨ r, r2, h2 ⟩
  rcases r with output | err
  swap
  · exact absurd h1' (h2 _ _ ga)
  obtain ⟨ g2, h2 ⟩ := h2
  show _ = some (Meaning.output output)
  rw [List.getElem?_eq_getElem lt, (unique_output _ _ _ _ g2 ga (h2.symm.trans h1')).1]

end Proofs
