import OxivaultSigner.Meaning.File
import OxivaultSigner.Proofs.Loops
import OxivaultSigner.Proofs.Wire

/-!
# Transactions

Reading inputs and outputs, one or many in a row.
-/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader)

namespace Proofs

open Spec

/-- An input together with its script, as `read_input` returns them. -/
def inputWithScript (p : core_rs.transactions.Input × Slice U8) : Spec.Input :=
  { txid := Meaning.bytes p.1.txid.val, vout := p.1.vout.val,
    script := Meaning.bytes p.2.val, sequence := p.1.sequence.val }

@[step]
theorem read_input_spec (reader : wire.Reader) :
    core_rs.transactions.read_input reader ⦃ r after =>
      Reads Input.Fits Input.bytes inputWithScript reader r after ⦄ := by
  unfold core_rs.transactions.read_input
  step as ⟨ r, r1, h1 ⟩
  rcases r with txid | e
  · question_mark
    obtain ⟨ g1, h1 ⟩ := h1
    step as ⟨ r, r2, h2 ⟩
    rcases r with vout | e
    · question_mark
      obtain ⟨ g2, h2 ⟩ := h2
      step as ⟨ r, r3, h3 ⟩
      rcases r with script | e
      · question_mark
        obtain ⟨ g3, h3 ⟩ := h3
        step as ⟨ r, r4, h4 ⟩
        rcases r with sequence | e
        · question_mark
          obtain ⟨ g4, h4 ⟩ := h4
          refine ⟨ ⟨ g1, g2, g3, g4 ⟩, ?_ ⟩
          simp only [h1, h2, h3, h4, id, Input.bytes, inputWithScript, List.append_assoc]
        · question_mark
          rintro i tail ⟨ f1, f2, f3, f4 ⟩ e
          simp only [Input.bytes, List.append_assoc] at e
          obtain ⟨ -, e1 ⟩ := List.append_inj (h1.symm.trans e) (g1.trans f1.symm)
          obtain ⟨ -, e2 ⟩ := unique_littleEndian 4 _ _ _ _ g2 f2 (h2.symm.trans e1)
          obtain ⟨ -, e3 ⟩ := unique_script _ _ _ _ g3 f3 (h3.symm.trans e2)
          exact h4 _ _ f4 e3
      · question_mark
        rintro i tail ⟨ f1, f2, f3, f4 ⟩ e
        simp only [Input.bytes, List.append_assoc] at e
        obtain ⟨ -, e1 ⟩ := List.append_inj (h1.symm.trans e) (g1.trans f1.symm)
        obtain ⟨ -, e2 ⟩ := unique_littleEndian 4 _ _ _ _ g2 f2 (h2.symm.trans e1)
        exact h3 _ _ f3 e2
    · question_mark
      rintro i tail ⟨ f1, f2, f3, f4 ⟩ e
      simp only [Input.bytes, List.append_assoc] at e
      obtain ⟨ -, e1 ⟩ := List.append_inj (h1.symm.trans e) (g1.trans f1.symm)
      exact h2 _ _ f2 e1
  · question_mark
    rintro i tail ⟨ f1, f2, f3, f4 ⟩ e
    simp only [Input.bytes, List.append_assoc] at e
    exact h1 _ _ f1 e

@[step]
theorem read_output_spec (reader : wire.Reader) :
    core_rs.transactions.read_output reader ⦃ r after =>
      Reads Output.Fits Output.bytes Meaning.output reader r after ⦄ := by
  unfold core_rs.transactions.read_output
  step as ⟨ r, r1, h1 ⟩
  rcases r with amount | e
  · question_mark
    obtain ⟨ g1, h1 ⟩ := h1
    step as ⟨ r, r2, h2 ⟩
    rcases r with script | e
    · question_mark
      obtain ⟨ g2, h2 ⟩ := h2
      refine ⟨ ⟨ g1, g2 ⟩, ?_ ⟩
      simp only [h1, h2, Output.bytes, Meaning.output, List.append_assoc]
    · question_mark
      rintro o tail ⟨ f1, f2 ⟩ e
      simp only [Output.bytes, List.append_assoc] at e
      obtain ⟨ -, e1 ⟩ := unique_littleEndian 8 _ _ _ _ g1 f1 (h1.symm.trans e)
      exact h2 _ _ f2 e1
  · question_mark
    rintro o tail ⟨ f1, f2 ⟩ e
    simp only [Output.bytes, List.append_assoc] at e
    exact h1 _ _ f1 e

/-- An input as the transaction to sign may have it. -/
def Unsigned (i : Spec.Input) : Prop := i.Fits ∧ i.script = []

/-! ## Many in a row -/

/-- `count` values in a row, each of them allowed. -/
def Many {α : Type} (good : α → Prop) (count : Nat) (l : List α) : Prop :=
  l.length = count ∧ ∀ a ∈ l, good a

/-- What a function promises that reads a value and keeps nothing of it. -/
def Skips {α β : Type} (good : α → Prop) (write : α → List UInt8)
    (before : wire.Reader) (r : core.result.Result β refusal.Refusal) (after : wire.Reader) :
    Prop :=
  match r with
  | .Ok _ => ∃ a, good a ∧ left before = write a ++ left after
  | .Err _ => ∀ a tail, good a → left before ≠ write a ++ tail

/-- Reading one value and then failing on the rest is failing on the whole. -/
theorem fail_later {α : Type} {good : α → Prop} {write : α → List UInt8} (one : Unique good write)
    {count : Nat} {b m : List UInt8} {a : α} (ga : good a) (h : b = write a ++ m)
    (fails : ∀ l tail, Many good count l → m ≠ l.flatMap write ++ tail) :
    ∀ l tail, Many good (count + 1) l → b ≠ l.flatMap write ++ tail := by
  rintro l tail ⟨ hl, gl ⟩ e
  obtain ⟨ x, xs, rfl ⟩ := List.exists_cons_of_length_eq_add_one hl
  simp only [List.flatMap_cons, List.append_assoc, List.mem_cons, forall_eq_or_imp,
    List.length_cons, Nat.add_right_cancel_iff] at e gl hl
  exact fails xs tail ⟨ hl, gl.2 ⟩ (one _ _ _ _ ga gl.1 (h.symm.trans e)).2

/-- Failing on the first value is failing on the whole. -/
theorem fail_first {α : Type} {good : α → Prop} {write : α → List UInt8}
    {count : Nat} {b : List UInt8} (fails : ∀ a tail, good a → b ≠ write a ++ tail) :
    ∀ l tail, Many good (count + 1) l → b ≠ l.flatMap write ++ tail := by
  rintro l tail ⟨ hl, gl ⟩ e
  obtain ⟨ x, xs, rfl ⟩ := List.exists_cons_of_length_eq_add_one hl
  simp only [List.flatMap_cons, List.append_assoc, List.mem_cons, forall_eq_or_imp] at e gl
  exact fails x _ gl.1 e

@[step]
theorem skip_input_list_loop_spec (iter : core.ops.range.Range U64) (reader : wire.Reader) :
    core_rs.transactions.skip_input_list_loop iter reader ⦃ r after =>
      Skips (Many Input.Fits (iter.end.val - iter.start.val)) (·.flatMap Input.bytes)
        reader r after ⦄ := by
  unfold core_rs.transactions.skip_input_list_loop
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
        refine ⟨ inputWithScript i :: l, ⟨ by simp [hl], by simpa using ⟨ g1, gl ⟩ ⟩, ?_ ⟩
        simp only [h1, h2, List.flatMap_cons, List.append_assoc]
      · exact fail_later unique_input g1 h1 h2
    · question_mark
      exact fail_first h1
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ [], ⟨ by simp; omega, by simp ⟩, by simp ⟩
termination_by iter.end.val - iter.start.val
decreasing_by simp_all

@[step]
theorem skip_outputs_loop_spec (iter : core.ops.range.Range U64) (reader : wire.Reader) :
    core_rs.transactions.skip_outputs_loop iter reader ⦃ r after =>
      Skips (Many Output.Fits (iter.end.val - iter.start.val)) (·.flatMap Output.bytes)
        reader r after ⦄ := by
  unfold core_rs.transactions.skip_outputs_loop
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
        refine ⟨ Meaning.output i :: l, ⟨ by simp [hl], by simpa using ⟨ g1, gl ⟩ ⟩, ?_ ⟩
        simp only [h1, h2, List.flatMap_cons, List.append_assoc]
      · exact fail_later unique_output g1 h1 h2
    · question_mark
      exact fail_first h1
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ [], ⟨ by simp; omega, by simp ⟩, by simp ⟩
termination_by iter.end.val - iter.start.val
decreasing_by simp_all

@[step]
theorem skip_outputs_spec (reader : wire.Reader) (count : U64) :
    core_rs.transactions.skip_outputs reader count ⦃ r after =>
      Skips (Many Output.Fits count.val) (·.flatMap Output.bytes) reader r after ⦄ := by
  have h := skip_outputs_loop_spec { start := 0#u64, «end» := count } reader
  simpa [core_rs.transactions.skip_outputs] using h

/-! ## Lists after their length -/

/-- A list as the format writes it: its length, then its items. -/
def counted {α : Type} (write : α → List UInt8) (l : List α) : List UInt8 :=
  compactSize l.length ++ l.flatMap write

theorem unique_counted {α : Type} {good : α → Prop} {write : α → List UInt8}
    (one : Unique good write) :
    Unique (fun l : List α => l.length < 2 ^ 64 ∧ ∀ a ∈ l, good a) (counted write) := by
  rintro a b r s ⟨ na, ga ⟩ ⟨ nb, gb ⟩ h
  simp only [counted, List.append_assoc] at h
  obtain ⟨ n, h1 ⟩ := unique_compactSize _ _ _ _ na nb h
  exact unique_many one b.length _ _ _ _ ⟨ n, ga ⟩ ⟨ rfl, gb ⟩ h1

theorem max_inputs : core_rs.transactions.MAX_INPUTS.val = maxInputs := by
  simp [core_rs.transactions.MAX_INPUTS, maxInputs]

theorem max_outputs : core_rs.transactions.MAX_OUTPUTS.val = maxOutputs := by
  simp [core_rs.transactions.MAX_OUTPUTS, maxOutputs]

theorem transaction_bytes (t : Spec.Transaction) :
    t.bytes = littleEndian 4 t.version ++ (counted Input.bytes t.inputs ++
      (counted Output.bytes t.outputs ++ littleEndian 4 t.lockTime)) := by
  simp only [Transaction.bytes, counted, List.append_assoc]

end Proofs
