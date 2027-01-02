import OxivaultSigner.Proofs.Unsigned
import OxivaultSigner.Spec.File

/-! # The transaction represented by the field maps of version 2 -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader)
open Spec

namespace Proofs.V2

theorem skip (reader : wire.Reader) (m : Map) (tail : List UInt8)
    (small : SmallMap m) (eq : left reader = m.bytes ++ tail) :
    core_rs.psbt.skip_map reader ⦃ r after => r = .Ok () ∧ left after = tail ⦄ := by
  apply WP.spec_mono (skip_map_spec reader)
  rintro ⟨(u|e), after⟩ h
  · obtain ⟨l, good, h⟩ := h
    exact ⟨rfl, (unique_short _ _ _ _ good (short small) (h.symm.trans eq)).2⟩
  · exact absurd eq (h m tail (short small))

def Inputs (ms : List Map) (init : Spec.V2.Locks) (fallback : Nat)
    (ins : List Input) (lock : Nat) : Prop :=
  List.Forall₂ (fun m i => Spec.V2.input m = some i) ms ins ∧
  ∃ last, ms.foldlM Spec.V2.Locks.includeInput init = some last ∧ last.choose fallback = some lock

theorem inputs_loop (iter : core.ops.range.Range Usize) (fallback : U32)
    (reader : wire.Reader) (state : core_rs.fields_v2.Locks) (ms : List Map)
    (len : ms.length = iter.end.val - iter.start.val)
    (small : ∀ m ∈ ms, SmallMap m) (eq : left reader = ms.flatMap Map.bytes) :
    core_rs.psbt.check_inputs_loop iter fallback reader state ⦃ r =>
      match r with
      | .Ok lock => ∃ ins, Inputs ms (locks state) fallback.val ins lock.val ∧
          ∀ i ∈ ins, Unsigned i
      | .Err _ => ∀ ins lock, ¬ Inputs ms (locks state) fallback.val ins lock ⦄ := by
  unfold core_rs.psbt.check_inputs_loop
  step as ⟨o, iter', hi⟩
  rcases hi with ⟨hlt, rfl, hs, he⟩ | ⟨hge, rfl⟩
  · cases ms with
    | nil => simp at len; omega
    | cons m ms =>
      simp only [List.flatMap_cons] at eq
      simp only [List.forall_mem_cons] at small
      simp only
      step as ⟨s, h⟩
      step with input s m _ small.1.1 (h.trans eq) as ⟨r, h1⟩
      rcases r with i | err
      swap
      · question_mark
        rintro ins lock ⟨rel, _⟩
        cases rel with
        | cons first _ => rw [h1] at first; contradiction
      question_mark
      step with add state s m _ small.1.1 (h.trans eq) as ⟨r, state', h2⟩
      rcases r with u | err
      swap
      · question_mark
        rintro ins lock ⟨_, last, fold, _⟩
        simp [List.foldlM_cons, h2] at fold
      question_mark
      step with skip reader m _ small.1 eq as ⟨r, next, hr, rest⟩
      subst hr
      question_mark
      apply WP.spec_mono (inputs_loop iter' fallback next state' ms
        (by rw [he, hs]; simp at len; omega) small.2 rest)
      rintro (lock | err) res
      · obtain ⟨ins, ⟨rel, last, fold, choice⟩, good⟩ := res
        refine ⟨Meaning.input i :: ins, ⟨.cons h1 rel, last, ?_, choice⟩, ?_⟩
        · simpa [List.foldlM_cons, h2] using fold
        · rw [List.forall_mem_cons]
          refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, rfl⟩, good⟩ <;> simp [Meaning.input, Meaning.bytes] <;> scalar_tac
      · rintro ins lock ⟨rel, last, fold, choice⟩
        cases rel with
        | cons _ tail =>
          exact res _ lock ⟨tail, last, by simpa [List.foldlM_cons, h2] using fold, choice⟩
  · have nil : ms = [] := List.length_eq_zero_iff.mp (by omega)
    subst ms
    simp only
    apply WP.spec_mono (choose state fallback)
    rintro (lock | err) res
    · exact ⟨[], ⟨.nil, locks state, rfl, res⟩, by simp⟩
    · rintro ins lock ⟨_, last, fold, choice⟩
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at fold
      subst last
      rw [res] at choice
      contradiction
termination_by ms.length

def Outputs (ms : List Map) (outs : List Output) : Prop :=
  List.Forall₂ (fun m o => Spec.V2.output m = some o) ms outs

theorem outputs_loop (iter : core.ops.range.Range Usize)
    (reader : wire.Reader) (ms : List Map)
    (len : ms.length = iter.end.val - iter.start.val)
    (small : ∀ m ∈ ms, SmallMap m) (eq : left reader = ms.flatMap Map.bytes) :
    core_rs.psbt.check_outputs_loop iter reader ⦃ r =>
      match r with
      | .Ok _ => ∃ outs, Outputs ms outs ∧ ∀ o ∈ outs, o.Fits
      | .Err _ => ∀ outs, ¬ Outputs ms outs ⦄ := by
  unfold core_rs.psbt.check_outputs_loop
  step as ⟨o, iter', hi⟩
  rcases hi with ⟨hlt, rfl, hs, he⟩ | ⟨hge, rfl⟩
  · cases ms with
    | nil => simp at len; omega
    | cons m ms =>
      simp only [List.flatMap_cons] at eq
      simp only [List.forall_mem_cons] at small
      simp only
      step as ⟨s, h⟩
      unfold core_rs.psbt.check_output
      step with output s m _ small.1.1 (h.trans eq) as ⟨r, h1⟩
      rcases r with out | err
      swap
      · question_mark
        intro outs rel
        cases rel with
        | cons first _ => rw [h1] at first; contradiction
      question_mark
      step with skip reader m _ small.1 eq as ⟨r, next, hr, rest⟩
      subst hr
      question_mark
      apply WP.spec_mono (outputs_loop iter' next ms
        (by rw [he, hs]; simp only [List.length_cons] at len; omega) small.2 rest)
      rintro (u | err) res
      · obtain ⟨outs, rel, good⟩ := res
        refine ⟨Meaning.output out :: outs, List.Forall₂.cons h1 rel, ?_⟩
        rw [List.forall_mem_cons]
        have := usize_fits_u64 out.script.len
        refine ⟨⟨?_, ?_⟩, good⟩ <;> simp only [Meaning.output, bytes_length] <;> scalar_tac
      · intro outs rel
        cases rel with
        | cons _ tail => exact res _ tail
  · have nil : ms = [] := List.length_eq_zero_iff.mp (by omega)
    subst ms
    simp only [WP.spec_ok]
    exact ⟨[], List.Forall₂.nil, by simp⟩
termination_by ms.length

theorem bounds {g : Map} {header : Spec.V2.Header} (h : Spec.V2.header g = some header) :
    0 < header.inputs ∧ header.inputs ≤ maxInputs ∧ 0 < header.outputs ∧
    header.outputs ≤ maxOutputs := by
  have size (k limit n : Nat) (hc : Spec.V2.count g k limit = some n) : 0 < n ∧ n ≤ limit := by
    simp [Spec.V2.count, Option.bind_eq_some_iff, guard] at hc
    grind
  simp only [Spec.V2.header, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ni, hi, no, ho, flags, _, eq⟩ := h
  have both := And.intro (size _ _ _ hi) (size _ _ _ ho)
  cases flags with
  | none =>
    cases eq
    exact ⟨both.1.1, both.1.2, both.2⟩
  | some v =>
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at eq
    obtain ⟨_, _, _, _, rfl⟩ := eq
    exact ⟨both.1.1, both.1.2, both.2⟩

end Proofs.V2
