import OxivaultSigner.Proofs.Hash
import OxivaultSigner.Proofs.Transactions

/-!
# Previous transactions

Read in place, with witness data or without, and hashed over the format without.
-/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader)

namespace Proofs

open Spec

/-! ## Inputs and outputs -/

@[step]
theorem skip_input_list_spec (reader : wire.Reader) (count : U64) :
    core_rs.transactions.skip_input_list reader count ⦃ r after =>
      Skips (Many Input.Fits count.val) (·.flatMap Input.bytes) reader r after ⦄ := by
  have h := skip_input_list_loop_spec { start := 0#u64, «end» := count } reader
  simpa [core_rs.transactions.skip_input_list] using h

/-- The inputs that a previous transaction may have. -/
def AnyInputs (l : List Spec.Input) : Prop :=
  (l ≠ [] ∧ l.length < 2 ^ 64) ∧ ∀ i ∈ l, i.Fits

@[step]
theorem skip_inputs_spec (reader : wire.Reader) :
    core_rs.transactions.skip_inputs reader ⦃ r after =>
      match r with
      | .Ok n => ∃ l, AnyInputs l ∧ n.val = l.length ∧
          left reader = counted Input.bytes l ++ left after
      | .Err _ => ∀ l tail, AnyInputs l → left reader ≠ counted Input.bytes l ++ tail ⦄ := by
  unfold core_rs.transactions.skip_inputs
  step as ⟨ r, r1, h1 ⟩
  rcases r with count | e
  · question_mark
    obtain ⟨ g1, h1 ⟩ := h1
    have length_is : ∀ (l : List Spec.Input) tail, AnyInputs l →
        left reader = counted Input.bytes l ++ tail →
        count.val = l.length ∧ left r1 = l.flatMap Input.bytes ++ tail := by
      rintro l tail ⟨ ⟨ -, n ⟩, - ⟩ e
      simp only [counted, List.append_assoc] at e
      exact unique_compactSize _ _ _ _ g1 n (h1.symm.trans e)
    split
    · rename_i h0
      question_mark
      refine fun l tail g e => g.1.1 ?_
      have := (length_is l tail g e).1
      exact List.length_eq_zero_iff.mp (by simp_all)
    · rename_i h0
      step as ⟨ r, r2, h2 ⟩
      rcases r with u | e
      · question_mark
        obtain ⟨ l, ⟨ i2, i3 ⟩, h2 ⟩ := h2
        refine ⟨ l, ⟨ ⟨ ?_, by rw [i2]; exact g1 ⟩, i3 ⟩, i2.symm, ?_ ⟩
        · rintro rfl
          exact h0 (UScalar.eq_of_val_eq (by simpa using i2.symm))
        · simp only [counted, i2, h1, h2, List.append_assoc]
      · question_mark
        intro l tail g e
        obtain ⟨ n, e' ⟩ := length_is l tail g e
        exact h2 l tail ⟨ n.symm, g.2 ⟩ e'
  · question_mark
    intro l tail g e
    simp only [counted, List.append_assoc] at e
    exact h1 _ _ g.1.2 e

/-- The outputs that a previous transaction may have. -/
def AnyOutputs (l : List Spec.Output) : Prop :=
  l.length < 2 ^ 64 ∧ ∀ o ∈ l, o.Fits

/-- Splits a list around position `n`. -/
theorem split_at {α : Type} {good : α → Prop} {l : List α} {n : Nat} (h : n < l.length)
    (g : ∀ a ∈ l, good a) : ∃ before a behind, l = before ++ a :: behind ∧
      Many good n before ∧ good a ∧ Many good (l.length - n - 1) behind := by
  refine ⟨ l.take n, l[n], l.drop (n + 1), by simp, ⟨ by simp; omega, ?_ ⟩, g _ (by simp),
    ⟨ by simp; omega, ?_ ⟩ ⟩
  · exact fun a ha => g a (List.mem_of_mem_take ha)
  · exact fun a ha => g a (List.mem_of_mem_drop ha)

@[step]
theorem pick_output_spec (reader : wire.Reader) (wanted : U64) :
    core_rs.transactions.pick_output reader wanted ⦃ r after =>
      match r with
      | .Ok o => ∃ l, AnyOutputs l ∧ l[wanted.val]? = some (Meaning.output o) ∧
          left reader = counted Output.bytes l ++ left after
      | .Err _ => ∀ l tail, AnyOutputs l → wanted.val < l.length →
          left reader ≠ counted Output.bytes l ++ tail ⦄ := by
  unfold core_rs.transactions.pick_output
  step as ⟨ r, r1, h1 ⟩
  rcases r with count | e
  · question_mark
    obtain ⟨ g1, h1 ⟩ := h1
    have length_is : ∀ (l : List Spec.Output) tail, AnyOutputs l →
        left reader = counted Output.bytes l ++ tail →
        count.val = l.length ∧ left r1 = l.flatMap Output.bytes ++ tail := by
      rintro l tail ⟨ n, - ⟩ e
      simp only [counted, List.append_assoc] at e
      exact unique_compactSize _ _ _ _ g1 n (h1.symm.trans e)
    split
    · question_mark
      intro l tail g w e
      have := (length_is l tail g e).1
      scalar_tac
    · rename_i h0
      step as ⟨ r, r2, h2 ⟩
      rcases r with u | e
      · question_mark
        obtain ⟨ l1, ⟨ n1, f1 ⟩, h2 ⟩ := h2
        step as ⟨ r, r3, h3 ⟩
        rcases r with o | e
        · question_mark
          obtain ⟨ f2, h3 ⟩ := h3
          step as ⟨ i, hi ⟩
          step as ⟨ rest, h_rest ⟩
          step as ⟨ r, r4, h4 ⟩
          rcases r with u | e
          · question_mark
            obtain ⟨ l3, ⟨ n3, f3 ⟩, h4 ⟩ := h4
            have n : (l1 ++ Meaning.output o :: l3).length = count.val := by
              simp only [List.length_append, List.length_cons, n1, n3]; scalar_tac
            refine ⟨ l1 ++ Meaning.output o :: l3, ⟨ by rw [n]; exact g1, ?_ ⟩, ?_, ?_ ⟩
            · intro a ha
              rcases List.mem_append.mp ha with ha | ha
              · exact f1 a ha
              · rcases List.mem_cons.mp ha with rfl | ha
                · exact f2
                · exact f3 a ha
            · rw [← n1, List.getElem?_append_right (le_refl _)]; simp
            · simp only [counted, n, h1, h2, h3, h4, List.flatMap_append, List.flatMap_cons,
                List.append_assoc]
          · question_mark
            intro l tail g w e
            obtain ⟨ n, e1 ⟩ := length_is l tail g e
            obtain ⟨ b, a, c, rfl, gb, ga, gc ⟩ := split_at w g.2
            simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc] at e1
            obtain ⟨ -, e2 ⟩ := unique_many unique_output _ _ _ _ _ ⟨ n1, f1 ⟩ gb (h2.symm.trans e1)
            obtain ⟨ -, e3 ⟩ := unique_output _ _ _ _ f2 ga (h3.symm.trans e2)
            refine h4 c tail ⟨ ?_, gc.2 ⟩ e3
            rw [gc.1]; scalar_tac
        · question_mark
          intro l tail g w e
          obtain ⟨ n, e1 ⟩ := length_is l tail g e
          obtain ⟨ b, a, c, rfl, gb, ga, gc ⟩ := split_at w g.2
          simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc] at e1
          obtain ⟨ -, e2 ⟩ := unique_many unique_output _ _ _ _ _ ⟨ n1, f1 ⟩ gb (h2.symm.trans e1)
          exact h3 _ _ ga e2
      · question_mark
        intro l tail g w e
        obtain ⟨ n, e1 ⟩ := length_is l tail g e
        obtain ⟨ b, a, c, rfl, gb, ga, gc ⟩ := split_at w g.2
        simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc] at e1
        exact h2 _ _ gb e1
  · question_mark
    intro l tail g w e
    simp only [counted, List.append_assoc] at e
    exact h1 _ _ g.1 e

/-! ## Witness data -/

theorem unique_witness : Unique Witness.Fits Witness.bytes := by
  intro a b r s ha hb h
  exact unique_counted unique_script a b r s ha hb h

@[step]
theorem skip_items_loop_spec (iter : core.ops.range.Range U64) (reader : wire.Reader) :
    core_rs.transactions.skip_items_loop iter reader ⦃ r after =>
      Skips (Many (·.length < 2 ^ 64) (iter.end.val - iter.start.val)) (·.flatMap scriptBytes)
        reader r after ⦄ := by
  unfold core_rs.transactions.skip_items_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · obtain ⟨ n, hn ⟩ : ∃ n, iter.end.val - iter.start.val = n + 1 := ⟨ _, (by omega :
      _ = (iter.end.val - iter.start.val - 1) + 1) ⟩
    have hn' : iter'.end.val - iter'.start.val = n := by rw [he, hs]; omega
    simp only
    rw [hn]
    step as ⟨ r, r1, h1 ⟩
    rcases r with i | e
    · question_mark
      obtain ⟨ g1, h1 ⟩ := h1
      step as ⟨ r, r2, h2 ⟩
      rw [hn'] at h2
      rcases r with u | e
      · obtain ⟨ l, ⟨ hl, gl ⟩, h2 ⟩ := h2
        refine ⟨ Meaning.bytes i.val :: l, ⟨ by simp [hl], by simpa using ⟨ g1, gl ⟩ ⟩, ?_ ⟩
        simp only [h1, h2, List.flatMap_cons, List.append_assoc]
      · exact fail_later unique_script g1 h1 h2
    · question_mark
      exact fail_first h1
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ [], ⟨ by simp; omega, by simp ⟩, by simp ⟩
termination_by iter.end.val - iter.start.val
decreasing_by simp_all

@[step]
theorem skip_items_spec (reader : wire.Reader) (count : U64) :
    core_rs.transactions.skip_items reader count ⦃ r after =>
      Skips (Many (·.length < 2 ^ 64) count.val) (·.flatMap scriptBytes) reader r after ⦄ := by
  have h := skip_items_loop_spec { start := 0#u64, «end» := count } reader
  simpa [core_rs.transactions.skip_items] using h

theorem find_witness_loop_spec (iter : core.ops.range.Range U64) (reader : wire.Reader)
    (found : Bool) :
    core_rs.transactions.find_witness_loop iter reader found ⦃ r after =>
      match r with
      | .Ok any => ∃ ws, Many Witness.Fits (iter.end.val - iter.start.val) ws ∧
          left reader = ws.flatMap Witness.bytes ++ left after ∧
          (any = true ↔ found = true ∨ ∃ w ∈ ws, w ≠ [])
      | .Err _ => ∀ ws tail, Many Witness.Fits (iter.end.val - iter.start.val) ws →
          left reader ≠ ws.flatMap Witness.bytes ++ tail ⦄ := by
  unfold core_rs.transactions.find_witness_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · obtain ⟨ n, hn ⟩ : ∃ n, iter.end.val - iter.start.val = n + 1 := ⟨ _, (by omega :
      _ = (iter.end.val - iter.start.val - 1) + 1) ⟩
    have hn' : iter'.end.val - iter'.start.val = n := by rw [he, hs]; omega
    simp only
    rw [hn]
    step as ⟨ r, r1, h1 ⟩
    rcases r with items | e
    · question_mark
      obtain ⟨ g1, h1 ⟩ := h1
      step as ⟨ r, r2, h2 ⟩
      rcases r with u | e
      · question_mark
        obtain ⟨ w, ⟨ hw, gw ⟩, h2 ⟩ := h2
        have fits : Witness.Fits w := ⟨ by rw [hw]; exact g1, gw ⟩
        have here : left reader = Witness.bytes w ++ left r2 := by
          rw [Witness.bytes, hw, h1, h2, List.append_assoc]
        have some_items : (items > 0#u64) ↔ w ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, hw]; scalar_tac
        have rest : ∀ b : Bool, (b = true ↔ found = true ∨ w ≠ []) →
            core_rs.transactions.find_witness_loop iter' r2 b ⦃ r after =>
              match r with
              | .Ok any => ∃ ws, Many Witness.Fits (n + 1) ws ∧
                  left reader = ws.flatMap Witness.bytes ++ left after ∧
                  (any = true ↔ found = true ∨ ∃ w ∈ ws, w ≠ [])
              | .Err _ => ∀ ws tail, Many Witness.Fits (n + 1) ws →
                  left reader ≠ ws.flatMap Witness.bytes ++ tail ⦄ := by
          intro b hb
          apply WP.spec_mono (find_witness_loop_spec iter' r2 b)
          rintro ⟨ r, after ⟩ h3
          simp only [WP.uncurry'_pair, hn'] at h3 ⊢
          rcases r with any | e
          · obtain ⟨ ws, ⟨ hl, gl ⟩, h3, h4 ⟩ := h3
            refine ⟨ w :: ws, ⟨ by simp [hl], by simpa using ⟨ fits, gl ⟩ ⟩, ?_, ?_ ⟩
            · rw [here, h3, List.flatMap_cons, List.append_assoc]
            · rw [h4, hb]; simp [or_assoc]
          · exact fail_later unique_witness fits here h3
        split
        · exact rest true (by simp_all)
        · exact rest _ (by simp_all)
      · question_mark
        apply fail_first
        rintro w tail ⟨ f1, f2 ⟩ e
        rw [Witness.bytes, List.append_assoc] at e
        obtain ⟨ l, e ⟩ := unique_compactSize _ _ _ _ g1 f1 (h1.symm.trans e)
        exact h2 w tail ⟨ l.symm, f2 ⟩ e
    · question_mark
      apply fail_first
      rintro w tail ⟨ f1, f2 ⟩ e
      rw [Witness.bytes, List.append_assoc] at e
      exact h1 _ _ f1 e
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ [], ⟨ by simp; omega, by simp ⟩, by simp, by simp ⟩
termination_by iter.end.val - iter.start.val
decreasing_by simp_all

/-- What may stand where the witness data goes: nothing, or one stack for each of `n` inputs. -/
def GoodWitness (n : Nat) : Option (List Witness) → Prop
  | none => True
  | some ws => ws.length = n ∧ (∀ w ∈ ws, w.Fits) ∧ ∃ w ∈ ws, w ≠ []

def witnessBytes : Option (List Witness) → List UInt8
  | none => []
  | some ws => ws.flatMap Witness.bytes

def markerBytes : Option (List Witness) → List UInt8
  | none => []
  | some _ => [0x00, 0x01]

@[step]
theorem skip_witnesses_spec (reader : wire.Reader) (inputs : U64) :
    core_rs.transactions.skip_witnesses reader inputs ⦃ r after =>
      match r with
      | .Ok _ => ∃ ws, GoodWitness inputs.val (some ws) ∧
          left reader = witnessBytes (some ws) ++ left after
      | .Err _ => ∀ ws tail, GoodWitness inputs.val (some ws) →
          left reader ≠ witnessBytes (some ws) ++ tail ⦄ := by
  unfold core_rs.transactions.skip_witnesses core_rs.transactions.find_witness
  have h := find_witness_loop_spec { start := 0#u64, «end» := inputs } reader false
  step with h as ⟨ r, r1, h1 ⟩
  simp only [Nat.sub_zero] at h1
  rcases r with any | e
  · question_mark
    obtain ⟨ ws, ⟨ l, f ⟩, h1, h2 ⟩ := h1
    split
    · rename_i yes
      question_mark
      exact ⟨ ws, ⟨ l, f, by simpa [yes] using h2 ⟩, h1 ⟩
    · rename_i no
      question_mark
      rintro ws' tail ⟨ l', f', some ⟩ e
      obtain ⟨ rfl, - ⟩ := unique_many unique_witness _ _ _ _ _ ⟨ l, f ⟩ ⟨ l', f' ⟩ (h1.symm.trans e)
      exact no (h2.mpr (.inr some))
  · question_mark
    rintro ws tail ⟨ l, f, - ⟩
    exact h1 ws tail ⟨ l, f ⟩

theorem four_bytes {l : List UInt8} (h : l.length = 4) : ∃ n < 2 ^ 32, l = littleEndian 4 n := by
  have := fromLE_toNat (l.map UInt8.toBitVec)
  simp only [List.length_map, h, List.map_map] at this
  refine ⟨ (BitVec.fromLEBytes (l.map UInt8.toBitVec)).toNat, ?_, ?_ ⟩
  · have b := (BitVec.fromLEBytes (l.map UInt8.toBitVec)).isLt
    simpa only [List.length_map, h] using b
  · rw [this.1]
    simp [Function.comp_def]

@[step]
theorem read_end_spec (reader : wire.Reader) (has_witness : Bool) (inputs : U64) :
    core_rs.transactions.read_end reader has_witness inputs ⦃ r _ =>
      match r with
      | .Ok l => ∃ w lock, GoodWitness inputs.val w ∧ lock < 2 ^ 32 ∧
          Meaning.bytes l.val = littleEndian 4 lock ∧
          left reader = witnessBytes w ++ littleEndian 4 lock ∧ w.isSome = has_witness
      | .Err _ => ∀ w lock, GoodWitness inputs.val w → w.isSome = has_witness → lock < 2 ^ 32 →
          left reader ≠ witnessBytes w ++ littleEndian 4 lock ⦄ := by
  -- The lock time and the end, wherever they start.
  have ending : ∀ r1 : wire.Reader, (do
      let (r, reader1) ← wire.Reader.take r1 4#u64
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← wire.Reader.finish reader1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok val, reader1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Slice U8) (core.convert.FromSame refusal.Refusal) residual
          ok (r2, reader1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Slice U8) (core.convert.FromSame refusal.Refusal) residual
        ok (r1, reader1)) ⦃ r _ =>
      match r with
      | .Ok l => ∃ lock, lock < 2 ^ 32 ∧ Meaning.bytes l.val = littleEndian 4 lock ∧
          left r1 = littleEndian 4 lock
      | .Err _ => ∀ lock, lock < 2 ^ 32 → left r1 ≠ littleEndian 4 lock ⦄ := by
    intro r1
    step as ⟨ r, r2, h ⟩
    rcases r with l | e
    · question_mark
      obtain ⟨ g, h ⟩ := h
      obtain ⟨ lock, small, hl ⟩ := four_bytes g
      simp only [id] at h hl g
      step as ⟨ r, h' ⟩
      rcases r with u | e
      · question_mark
        exact ⟨ lock, small, hl, by rw [h, h', hl, List.append_nil] ⟩
      · question_mark
        intro lock' small' e
        rw [h, ← List.append_nil (littleEndian 4 lock')] at e
        exact h' (List.append_inj e (by rw [g]; simp)).2
    · question_mark
      intro lock small e
      exact h (littleEndian 4 lock) [] (by simp) (by rw [e]; simp)
  unfold core_rs.transactions.read_end
  split
  · rename_i yes
    step as ⟨ r, r1, h ⟩
    rcases r with u | e
    · question_mark
      obtain ⟨ ws, g, h ⟩ := h
      apply WP.spec_mono (ending r1)
      rintro ⟨ r, r2 ⟩ h2
      simp only [WP.uncurry'_pair] at h2 ⊢
      rcases r with l | e
      · obtain ⟨ lock, small, hl, h2 ⟩ := h2
        exact ⟨ some ws, lock, g, small, hl, by rw [h, h2], by simp [yes] ⟩
      · intro w lock g' s small e
        obtain ⟨ ws', rfl ⟩ := Option.isSome_iff_exists.mp (s.trans yes)
        exact h2 lock small (unique_many unique_witness _ _ _ _ _ ⟨ g.1, g.2.1 ⟩
          ⟨ g'.1, g'.2.1 ⟩ (h.symm.trans e)).2
    · question_mark
      intro w lock g' s small e
      obtain ⟨ ws', rfl ⟩ := Option.isSome_iff_exists.mp (s.trans yes)
      exact h ws' _ g' e
  · rename_i no
    apply WP.spec_mono (ending reader)
    rintro ⟨ r, r2 ⟩ h2
    simp only [WP.uncurry'_pair] at h2 ⊢
    rcases r with l | e
    · obtain ⟨ lock, small, hl, h2 ⟩ := h2
      exact ⟨ none, lock, trivial, small, hl, by simpa [witnessBytes] using h2, by simp_all ⟩
    · intro w lock g' s small e
      have : w = none := by cases w <;> simp_all
      subst this
      exact h2 lock small (by simpa [witnessBytes] using e)

/-! ## Both formats at once -/

theorem either_iff (bytes : List UInt8) (t : Spec.Transaction) : EncodesEither bytes t ↔
    t.Fits ∧ ∃ w, GoodWitness t.inputs.length w ∧
      bytes = littleEndian 4 t.version ++ (markerBytes w ++ (counted Input.bytes t.inputs ++
        (counted Output.bytes t.outputs ++ (witnessBytes w ++ littleEndian 4 t.lockTime)))) := by
  constructor
  · rintro (⟨ f, e ⟩ | ⟨ ws, f, l, g, s, e ⟩)
    · exact ⟨ f, none, trivial, by rw [← e, transaction_bytes]; rfl ⟩
    · refine ⟨ f, some ws, ⟨ l, g, s ⟩, ?_ ⟩
      rw [← e]
      simp only [Transaction.bytesWithWitness, counted, markerBytes, witnessBytes,
        List.append_assoc]
  · rintro ⟨ f, _ | ws, g, e ⟩
    · exact .inl ⟨ f, by rw [e, transaction_bytes]; rfl ⟩
    · refine .inr ⟨ ws, f, g.1, g.2.1, g.2.2, ?_ ⟩
      rw [e]
      simp only [Transaction.bytesWithWitness, counted, markerBytes, witnessBytes,
        List.append_assoc]

/-- A list of inputs never looks like the marker of the witness format. -/
theorem inputs_not_marker {l : List Spec.Input} (h : AnyInputs l) (tail tail' : List UInt8) :
    counted Input.bytes l ++ tail ≠ 0x00 :: tail' := by
  intro e
  rw [counted, List.append_assoc] at e
  have zero : (0x00 :: tail' : List UInt8) = compactSize 0 ++ tail' := by
    simp [compactSize, littleEndian]
  have := (unique_compactSize _ _ _ _ h.1.2 (by decide) (e.trans zero)).1
  exact h.1.1 (List.length_eq_zero_iff.mp this)

@[step]
theorem witness_marker_spec (self : wire.Reader) :
    core_rs.wire.Reader.witness_marker self ⦃ found after =>
      (found = true ∧ left self = 0x00 :: 0x01 :: left after) ∨
      (found = false ∧ after = self ∧ ∀ tail, left self ≠ 0x00 :: 0x01 :: tail) ⦄ := by
  unfold core_rs.wire.Reader.witness_marker
  have cases : (∃ a b rest, self.rest.val = a :: b :: rest) ∨ self.rest.val.length < 2 := by
    match self.rest.val with
    | [] | [_] => right; simp
    | a :: b :: rest => exact .inl ⟨ a, b, rest, rfl ⟩
  rcases cases with ⟨ a, b, rest, h ⟩ | h
  · have l : left self = Meaning.byte a :: Meaning.byte b :: Meaning.bytes rest := by
      simp [left, h, Meaning.bytes]
    have zero : Meaning.byte a = 0x00 ↔ a = 0#u8 := by
      constructor
      · intro e; exact byte_injective (e.trans (by rfl))
      · rintro rfl; rfl
    have one : Meaning.byte b = 0x01 ↔ b = 1#u8 := by
      constructor
      · intro e; exact byte_injective (e.trans (by rfl))
      · rintro rfl; rfl
    have long : 2 ≤ self.rest.val.length := by simp [h]
    simp only
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨ a', ha ⟩
    obtain rfl : a' = a := by simp [ha, h]
    split
    · rename_i a0
      step as ⟨ b', hb ⟩
      obtain rfl : b' = b := by simp [hb, h]
      by_cases b1 : b' = 1#u8
      · simp only [b1, decide_true, ite_true]
        step as ⟨ s, hs ⟩
        rw [l, zero.mpr a0, one.mpr b1]
        simp [left, hs, h]
      · simp only [b1, decide_false, Bool.false_eq_true, ite_false, WP.spec_ok, WP.uncurry'_pair]
        refine .inr ⟨ trivial, trivial, fun tail e => b1 (one.mp ?_) ⟩
        rw [l] at e; simp only [List.cons.injEq] at e; exact e.2.1
    · rename_i a0
      simp only [Std.bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok, WP.uncurry'_pair]
      refine .inr ⟨ trivial, trivial, fun tail e => a0 (zero.mp ?_) ⟩
      rw [l] at e; simp only [List.cons.injEq] at e; exact e.1
  · simp only
    rw [ite_eq_right (by scalar_tac)]
    simp only [Std.bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok, WP.uncurry'_pair]
    refine .inr ⟨ trivial, trivial, fun tail e => ?_ ⟩
    have := congrArg List.length e
    simp only [left, bytes_length, List.length_cons] at this
    omega

/-- The bytes of a transaction determine it, in either format. -/
theorem either_unique {bytes : List UInt8} {t t' : Spec.Transaction}
    (h : EncodesEither bytes t) (h' : EncodesEither bytes t') : t = t' := by
  obtain ⟨ ⟨ f1, f2, f3, f4, f5, f6, f7 ⟩, w, g, e ⟩ := (either_iff _ _).mp h
  obtain ⟨ ⟨ k1, k2, k3, k4, k5, k6, k7 ⟩, w', g', e' ⟩ := (either_iff _ _).mp h'
  obtain ⟨ v, i, o, l ⟩ := t
  obtain ⟨ v', i', o', l' ⟩ := t'
  dsimp only at *
  obtain ⟨ rfl, e1 ⟩ := unique_littleEndian 4 _ _ _ _ f1 k1 (e.symm.trans e')
  have rest : counted Input.bytes i ++ (counted Output.bytes o ++
        (witnessBytes w ++ littleEndian 4 l)) =
      counted Input.bytes i' ++ (counted Output.bytes o' ++
        (witnessBytes w' ++ littleEndian 4 l')) ∧ w.isSome = w'.isSome := by
    rcases w with _ | ws <;> rcases w' with _ | ws' <;>
      simp only [markerBytes, List.nil_append, List.cons_append] at e1
    · exact ⟨ e1, rfl ⟩
    · exact absurd e1 (inputs_not_marker ⟨ ⟨ f3, f4 ⟩, f6 ⟩ _ _)
    · exact absurd e1.symm (inputs_not_marker ⟨ ⟨ k3, k4 ⟩, k6 ⟩ _ _)
    · simp only [List.cons.injEq, true_and] at e1
      exact ⟨ e1, rfl ⟩
  obtain ⟨ rfl, e2 ⟩ := unique_counted unique_input _ _ _ _ ⟨ f4, f6 ⟩ ⟨ k4, k6 ⟩ rest.1
  obtain ⟨ rfl, e3 ⟩ := unique_counted unique_output _ _ _ _ ⟨ f5, f7 ⟩ ⟨ k5, k7 ⟩ e2
  have last : littleEndian 4 l = littleEndian 4 l' := by
    rcases w with _ | ws <;> rcases w' with _ | ws'
    · exact e3
    · exact absurd rest.2 (by simp)
    · exact absurd rest.2 (by simp)
    · exact (unique_many unique_witness _ _ _ _ _ ⟨ g.1, g.2.1 ⟩ ⟨ g'.1, g'.2.1 ⟩ e3).2
  rw [littleEndian_inj (count := 4) (by norm_num; omega) (by norm_num; omega) last]

@[step]
theorem rest_spec (self : wire.Reader) : core_rs.wire.Reader.impl.rest self ⦃ s =>
    Meaning.bytes s.val = left self ⦄ := by
  simp [core_rs.wire.Reader.impl.rest, left]

/-- What was read since `start`, if that is known to be `written`. -/
theorem since_spec (self : wire.Reader) (start : Slice U8) (written : List UInt8)
    (h : Meaning.bytes start.val = written ++ left self) :
    core_rs.wire.Reader.since self start ⦃ s => Meaning.bytes s.val = written ⦄ := by
  unfold core_rs.wire.Reader.since
  have lengths := congrArg List.length h
  simp only [bytes_length, List.length_append, left] at lengths
  step as ⟨ n, hn ⟩
  step as ⟨ s, hs ⟩
  have : s.val = start.val.take n.val := by simp_all [List.slice]
  rw [this, Meaning.bytes, List.map_take]
  show (Meaning.bytes start.val).take _ = _
  rw [h, List.take_append_of_le_length (by scalar_tac), List.take_of_length_le (by scalar_tac)]

@[step]
theorem txid_of_spec (version body lock_time : Slice U8) :
    core_rs.transactions.txid version body lock_time ⦃ d => Meaning.bytes d.val =
      hash256 (Meaning.bytes version.val ++ Meaning.bytes body.val ++
        Meaning.bytes lock_time.val) ⦄ := by
  unfold core_rs.transactions.txid
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  step with update_hashing h version [] hh as ⟨ h1, h_h1 ⟩
  step with update_hashing h1 body _ h_h1 as ⟨ h2, h_h2 ⟩
  step with update_hashing h2 lock_time _ h_h2 as ⟨ h3, h_h3 ⟩
  simpa using finish_twice_spec _ _ h_h3

/-- What comes back is the ID and the wanted output of the transaction that the bytes are. -/
@[step]
theorem previous_output_spec (bytes : Slice U8) (wanted : U32) :
    core_rs.transactions.previous_output bytes wanted ⦃ r =>
      match r with
      | .Ok (id, o) => ∃ t, EncodesEither (Meaning.bytes bytes.val) t ∧
          Meaning.bytes id.val = t.id ∧ t.outputs[wanted.val]? = some (Meaning.output o)
      | .Err _ => ∀ t, EncodesEither (Meaning.bytes bytes.val) t →
          t.outputs.length ≤ wanted.val ⦄ := by
  unfold core_rs.transactions.previous_output
  step as ⟨ r0, h0 ⟩
  rw [← h0]
  step as ⟨ r, r1, h1 ⟩
  -- `known` follows the reader: what is left of any transaction that the bytes could be.
  have known : ∀ (t : Spec.Transaction) w, t.Fits → GoodWitness t.inputs.length w →
      left r0 = littleEndian 4 t.version ++ (markerBytes w ++ (counted Input.bytes t.inputs ++
        (counted Output.bytes t.outputs ++ (witnessBytes w ++ littleEndian 4 t.lockTime)))) →
      t.version < 2 ^ 32 ∧ t.lockTime < 2 ^ 32 ∧ AnyInputs t.inputs ∧ AnyOutputs t.outputs :=
    fun t w ⟨ f1, f2, f3, f4, f5, f6, f7 ⟩ _ _ => ⟨ f1, f2, ⟨ ⟨ f3, f4 ⟩, f6 ⟩, ⟨ f5, f7 ⟩ ⟩
  have small : ∀ l, AnyInputs l → l.length < 2 ^ 64 ∧ ∀ i ∈ l, i.Fits := fun l h => ⟨ h.1.2, h.2 ⟩
  rcases r with version | e
  swap
  · question_mark
    intro t en
    obtain ⟨ f, w, g, e ⟩ := (either_iff _ _).mp en
    exact absurd e (h1 _ _ (by simp))
  question_mark
  obtain ⟨ g1, h1 ⟩ := h1
  obtain ⟨ v, small_v, hv ⟩ := four_bytes g1
  simp only [id] at h1 hv
  rw [hv] at h1
  step as ⟨ marked, r2, h2 ⟩
  replace known : ∀ (t : Spec.Transaction) w, t.Fits → GoodWitness t.inputs.length w →
      left r0 = littleEndian 4 t.version ++ (markerBytes w ++ (counted Input.bytes t.inputs ++
        (counted Output.bytes t.outputs ++ (witnessBytes w ++ littleEndian 4 t.lockTime)))) →
      w.isSome = marked ∧ left r2 = counted Input.bytes t.inputs ++
        (counted Output.bytes t.outputs ++ (witnessBytes w ++ littleEndian 4 t.lockTime)) := by
    intro t w f g e
    obtain ⟨ k1, k2, k3, k4 ⟩ := known t w f g e
    have e1 := (unique_littleEndian 4 _ _ _ _ small_v k1 (h1.symm.trans e)).2
    rcases w with _ | ws <;> rcases h2 with ⟨ rfl, h2 ⟩ | ⟨ rfl, rfl, h2 ⟩
    · exact absurd (e1.symm.trans h2) (inputs_not_marker k3 _ _)
    · exact ⟨ rfl, e1 ⟩
    · rw [h2] at e1
      simp only [markerBytes, List.cons_append, List.nil_append, List.cons.injEq, true_and] at e1
      exact ⟨ rfl, e1 ⟩
    · exact absurd e1 (h2 _)
  have kinds : ∀ t : Spec.Transaction, t.Fits → AnyInputs t.inputs ∧ AnyOutputs t.outputs :=
    fun t ⟨ f1, f2, f3, f4, f5, f6, f7 ⟩ => ⟨ ⟨ ⟨ f3, f4 ⟩, f6 ⟩, ⟨ f5, f7 ⟩ ⟩
  step as ⟨ start, h_start ⟩
  step as ⟨ r, r3, h3 ⟩
  rcases r with count | e
  swap
  · question_mark
    intro t en
    obtain ⟨ f, w, g, e ⟩ := (either_iff _ _).mp en
    exact absurd (known t w f g e).2 (h3 _ _ (kinds t f).1)
  question_mark
  obtain ⟨ inputs, g3, count_is, h3 ⟩ := h3
  step with UScalar.cast_inBounds_spec as ⟨ w32, hw ⟩
  step as ⟨ r, r4, h4 ⟩
  rw [hw] at h4
  replace known : ∀ (t : Spec.Transaction) w, t.Fits → GoodWitness t.inputs.length w →
      left r0 = littleEndian 4 t.version ++ (markerBytes w ++ (counted Input.bytes t.inputs ++
        (counted Output.bytes t.outputs ++ (witnessBytes w ++ littleEndian 4 t.lockTime)))) →
      w.isSome = marked ∧ t.inputs = inputs ∧ left r3 =
        counted Output.bytes t.outputs ++ (witnessBytes w ++ littleEndian 4 t.lockTime) := by
    intro t w f g e
    obtain ⟨ m, e2 ⟩ := known t w f g e
    obtain ⟨ i, e3 ⟩ := unique_counted unique_input _ _ _ _ (small _ g3) (small _ (kinds t f).1)
      (h3.symm.trans e2)
    exact ⟨ m, i.symm, e3 ⟩
  rcases r with o | e
  swap
  · question_mark
    intro t en
    obtain ⟨ f, w, g, e ⟩ := (either_iff _ _).mp en
    by_contra more
    exact h4 _ _ (kinds t f).2 (by omega) (known t w f g e).2.2
  question_mark
  obtain ⟨ outputs, g4, pick, h4 ⟩ := h4
  -- The bytes between the two places are the inputs and the outputs.
  step with since_spec r4 start (counted Input.bytes inputs ++ counted Output.bytes outputs)
    (by rw [h_start, h3, h4, List.append_assoc]) as ⟨ body, body_is ⟩
  step as ⟨ r, r5, h5 ⟩
  rcases r with lock_time | e
  swap
  · question_mark
    intro t en
    obtain ⟨ f, w, g, e ⟩ := (either_iff _ _).mp en
    obtain ⟨ m, i, e4 ⟩ := known t w f g e
    have e5 := (unique_counted unique_output _ _ _ _ g4 (kinds t f).2 (h4.symm.trans e4)).2
    exact absurd e5 (h5 w _ (by rw [count_is, ← i]; exact g) m f.2.1)
  question_mark
  obtain ⟨ w, lock, g5, small_lock, hl, h5, m ⟩ := h5
  step as ⟨ d, hd ⟩
  refine ⟨ ⟨ v, inputs, outputs, lock ⟩, (either_iff _ _).mpr ⟨ ⟨ small_v, small_lock, g3.1.1,
    g3.1.2, g4.1, g3.2, g4.2 ⟩, w, by rw [← count_is]; exact g5, ?_ ⟩, ?_, pick ⟩
  · rw [h1, ← h5, ← h4, ← h3]
    rcases w with _ | ws <;> rcases h2 with ⟨ rfl, h2 ⟩ | ⟨ rfl, rfl, h2 ⟩ <;>
      simp_all [markerBytes]
  · rw [hd, hv, body_is, hl, Transaction.id, transaction_bytes]
    simp only [List.append_assoc]

end Proofs
