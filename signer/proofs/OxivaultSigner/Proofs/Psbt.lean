import OxivaultSigner.Spec.File
import OxivaultSigner.Proofs.Version2

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader psbt.Pair)

namespace Proofs

open Spec

/-! ## The whole file -/

@[step]
theorem read_magic_spec (reader : wire.Reader) :
    core_rs.psbt.read_magic reader ⦃ r after =>
      match r with
      | .Ok _ => left reader = magic ++ left after
      | .Err _ => ∀ tail, left reader ≠ magic ++ tail ⦄ := by
  unfold core_rs.psbt.read_magic
  have hm : Meaning.bytes (core_rs.psbt.MAGIC.to_slice).val = magic := by
    simp [core_rs.psbt.MAGIC, Array.to_slice, Array.make]; rfl
  step as ⟨ r, r1, h1 ⟩
  rcases r with v | e
  swap
  · question_mark
    exact fun tail => h1 magic tail rfl
  question_mark
  obtain ⟨ g1, h1 ⟩ := h1
  step as ⟨ expected, h_expected ⟩
  step as ⟨ other, h2 ⟩
  rw [h_expected, hm] at h2
  split
  · rename_i yes
    simp only [WP.spec_ok, WP.uncurry'_pair]
    intro tail e
    exact h2.mp yes (List.append_inj (h1.symm.trans e) g1).1
  · rename_i no
    simp only [WP.spec_ok, WP.uncurry'_pair]
    have : Meaning.bytes v.val = magic := by by_contra n; exact no (h2.mpr n)
    rw [h1, ← this]; rfl

/-- The version field, as the map has it, is one that is allowed. -/
def Version0 (value : Option (List UInt8)) : Prop :=
  value = none ∨ value = some (littleEndian 4 0)

@[step]
theorem check_version_spec (version : Option (Slice U8)) :
    core_rs.psbt.check_version version ⦃ r =>
      match r with
      | .Ok _ => Version0 (version.map fun s => Meaning.bytes s.val)
      | .Err _ => ¬ Version0 (version.map fun s => Meaning.bytes s.val) ⦄ := by
  unfold core_rs.psbt.check_version
  rcases version with _ | value
  · simp only [WP.spec_ok]; exact .inl rfl
  have iff : Version0 ((some value).map fun s => Meaning.bytes s.val) ↔
      Meaning.bytes value.val = littleEndian 4 0 := by simp [Version0]
  simp only [iff]
  step as ⟨ r0, h0 ⟩
  rw [← h0]
  step as ⟨ r, r1, h1 ⟩
  rcases r with v | e
  swap
  · question_mark
    exact fun e => h1 0 [] (by simp) (by rw [e, List.append_nil])
  question_mark
  obtain ⟨ g1, h1 ⟩ := h1
  have known : left r0 = littleEndian 4 0 → v.val = 0 ∧ left r1 = [] := fun e =>
    unique_littleEndian 4 _ _ _ _ g1 (by simp) (h1.symm.trans (e.trans (List.append_nil _).symm))
  step as ⟨ r, h2 ⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun e => h2 (known e).2
  question_mark
  split
  · simp only [WP.spec_ok]
    rw [h1, h2, List.append_nil]; rfl
  · simp only [WP.spec_ok]
    exact fun e => by have := (known e).1; exact absurd this (by decide)
  · rename_i n _
    simp only [WP.spec_ok]
    exact fun e => n (UScalar.eq_of_val_eq (known e).1)

/-! ## Fields excluded from version 0 -/

theorem check_v0_map_spec (reader : wire.Reader) (first last : U64) (m : Map)
    (tail : List UInt8) (f : Fields m) (h : left reader = m.bytes ++ tail) :
    core_rs.psbt.check_v0_map reader first last ⦃ r after =>
      match r with
      | .Ok _ => m.Excludes first.val last.val ∧ left after = tail
      | .Err _ => ¬ m.Excludes first.val last.val ⦄ := by
  unfold core_rs.psbt.check_v0_map core_rs.psbt.check_v0_map_loop
  step with next_pair_spec reader m tail f h as ⟨ r, r1, h1 ⟩
  rcases h1 with ⟨ rfl, rfl, done ⟩ | ⟨ p, m, rfl, rfl, _, f', h1 ⟩
  · question_mark
    exact ⟨by simp [Map.Excludes], done⟩
  · question_mark
    have incl : Map.Excludes (pair p :: m) first.val last.val ↔
        ¬(first.val ≤ p.kind.val ∧ p.kind.val ≤ last.val) ∧ Map.Excludes m first.val last.val := by
      simp [Map.Excludes, pair]
    simp only [incl]
    split_ifs
    · simp only [WP.spec_ok, WP.uncurry'_pair]
      exact fun bad => bad.1 (by scalar_tac)
    all_goals
      have out : ¬(first.val ≤ p.kind.val ∧ p.kind.val ≤ last.val) := by scalar_tac
      simp only [out, not_false_eq_true, true_and]
      exact check_v0_map_spec r1 first last m tail f' h1
termination_by m.length

theorem check_v0_loop_spec (iter : core.ops.range.Range Usize) (reader : wire.Reader)
    (first last : U64) (maps : List Map) (tail : List UInt8)
    (len : maps.length = iter.end.val - iter.start.val) (f : ∀ m ∈ maps, Fields m)
    (h : left reader = maps.flatMap Map.bytes ++ tail) :
    core_rs.psbt.check_v0_loop iter first last reader ⦃ r =>
      match r with
      | .Ok _ => ∀ m ∈ maps, m.Excludes first.val last.val
      | .Err _ => ¬ ∀ m ∈ maps, m.Excludes first.val last.val ⦄ := by
  unfold core_rs.psbt.check_v0_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · cases maps with
    | nil => simp at len; omega
    | cons m ms =>
      simp only [List.flatMap_cons, List.append_assoc] at h
      simp only [List.forall_mem_cons] at f ⊢
      step with check_v0_map_spec reader first last m _ f.1 h as ⟨ r, r1, hr ⟩
      rcases r with u | e
      · question_mark
        apply WP.spec_mono (check_v0_loop_spec iter' r1 first last ms tail
          (by rw [he, hs]; simp only [List.length_cons] at len; omega) f.2 hr.2)
        rintro (u|e) hh
        · exact ⟨hr.1, hh⟩
        · exact fun ok => hh ok.2
      · question_mark
        exact fun ok => hr ok.1
  · have : maps = [] := List.length_eq_zero_iff.mp (by omega)
    simp [WP.spec_ok, this]
termination_by maps.length

theorem check_v0_spec (s : Slice U8) (count : Usize) (first last : U64) (maps : List Map)
    (tail : List UInt8) (len : maps.length = count.val) (f : ∀ m ∈ maps, Fields m)
    (h : Meaning.bytes s.val = maps.flatMap Map.bytes ++ tail) :
    core_rs.psbt.check_v0 s count first last ⦃ r =>
      match r with
      | .Ok _ => ∀ m ∈ maps, m.Excludes first.val last.val
      | .Err _ => ¬ ∀ m ∈ maps, m.Excludes first.val last.val ⦄ := by
  unfold core_rs.psbt.check_v0
  step as ⟨ reader, hr ⟩
  exact check_v0_loop_spec {start := 0#usize, «end» := count} reader first last maps tail
    (by simpa using len) f (hr.trans h)

/-- What a file read in place stands for. -/
structure IsFile (r : core_rs.psbt.Psbt) (p : Psbt) (t : Spec.Transaction) : Prop where
  head : Meaning.bytes r.head.val = magic ++ p.global.bytes
  transaction : Stands r.transaction t
  inputs : Meaning.bytes r.inputs.val = p.inputs.flatMap Map.bytes
  outputs : Meaning.bytes r.outputs.val = p.outputs.flatMap Map.bytes
  valid : p.For t
  small : p.Small


theorem version_disjoint {p : Psbt} {t : Spec.Transaction} (v : p.Version0 t)
    (h : p.global.Has globalVersion (some (littleEndian 4 2))) : False := by
  rcases v.version with none | zero
  · cases has_unique none h
  · exact (by decide : some (littleEndian 4 0) ≠ some (littleEndian 4 2)) (has_unique zero h)

theorem is_two (value : Option (Slice U8)) :
    core_rs.psbt.is_v2 value ⦃ b =>
      b = true ↔ value.map (fun s => Meaning.bytes s.val) = some (littleEndian 4 2) ⦄ := by
  unfold core_rs.psbt.is_v2
  cases value with
  | none => simp [WP.spec_ok]
  | some v =>
    simp only [lift, Std.bind_ok]
    step as ⟨b, hb⟩
    simp only [Option.map_some, Option.some.injEq]
    rw [hb]
    rfl

theorem parse_two (file head global : Slice U8) (reader : wire.Reader) (g : Map)
    (fg : g.Fits) (sg : g.length ≤ maxFields)
    (version : g.Has globalVersion (some (littleEndian 4 2)))
    (hhead : Meaning.bytes head.val = magic ++ g.bytes)
    (hg : Meaning.bytes global.val = g.bytes ++ left reader)
    (bytes : Meaning.bytes file.val = magic ++ (g.bytes ++ left reader)) :
    core_rs.psbt.read_v2 head global reader ⦃ r =>
      match r with
      | .Ok r => ∃ p t, IsFile r p t ∧ p.bytes = Meaning.bytes file.val
      | .Err _ => ∀ (p : Psbt) t, p.For t → p.Small → p.bytes ≠ Meaning.bytes file.val ⦄ := by
  unfold core_rs.psbt.read_v2
  have known (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = Meaning.bytes file.val) :
      p.global = g ∧ left reader = p.inputs.flatMap Map.bytes ++ p.outputs.flatMap Map.bytes ∧
      p.Version2 t := by
    rw [bytes, Psbt.bytes, List.append_assoc, List.append_assoc] at e
    obtain ⟨eq, rest⟩ := unique_map _ _ _ _ v.global fg (List.append_cancel_left e)
    refine ⟨eq, rest.symm, v.format.resolve_left ?_⟩
    exact fun zero => version_disjoint zero (by rw [eq]; exact version)
  step with V2.header global g _ fg hg as ⟨r, h⟩
  rcases r with hd | err
  swap
  · question_mark
    intro p t v _ e
    obtain ⟨eq, _, _, a, _, ha, _⟩ := known p t v e
    rw [eq, h] at ha
    contradiction
  question_mark
  change Spec.V2.header g = some (V2.headerValue hd) at h
  have counts (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = Meaning.bytes file.val) :
      p.inputs.length = hd.inputs.val ∧ p.outputs.length = hd.outputs.val := by
    obtain ⟨eq, _, _, a, _, ha, _, hi, ho, _⟩ := known p t v e
    rw [eq, h] at ha
    obtain rfl := Option.some.inj ha
    exact ⟨v.inputMaps.trans hi.symm, v.outputMaps.trans ho.symm⟩
  step as ⟨start, hs⟩
  step as ⟨r, r1, h1⟩
  rcases r with u | err
  swap
  · question_mark
    intro p t v small e
    exact h1 _ _ ⟨(counts p t v e).1, fun m hm => ⟨v.inputs m hm, small.inputs m hm⟩⟩ (known p t v e).2.1
  question_mark
  obtain ⟨ins, gi, h1⟩ := h1
  have inputs (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = Meaning.bytes file.val) :
      ins = p.inputs ∧ left r1 = p.outputs.flatMap Map.bytes :=
    unique_many unique_map _ _ _ _ _ ⟨gi.1, fun m hm => (gi.2 m hm).1⟩
      ⟨(counts p t v e).1, v.inputs⟩ (h1.symm.trans (known p t v e).2.1)
  step with since_spec r1 start _ (hs.trans h1) as ⟨si, si_eq⟩
  step as ⟨so, so_eq⟩
  step as ⟨r, r2, h2⟩
  rcases r with u | err
  swap
  · question_mark
    intro p t v small e
    exact h2 _ [] ⟨(counts p t v e).2, fun m hm => ⟨v.outputs m hm, small.outputs m hm⟩⟩
      (by rw [List.append_nil]; exact (inputs p t v e).2)
  question_mark
  obtain ⟨outs, go, h2⟩ := h2
  have outputs (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = Meaning.bytes file.val) :
      outs = p.outputs ∧ left r2 = [] :=
    unique_many unique_map _ _ _ _ _ ⟨go.1, fun m hm => (go.2 m hm).1⟩
      ⟨(counts p t v e).2, v.outputs⟩ (h2.symm.trans ((inputs p t v e).2.trans (List.append_nil _).symm))
  step as ⟨r, finish⟩
  rcases r with u | err
  swap
  · question_mark
    exact fun p t v _ e => finish (outputs p t v e).2
  question_mark
  rw [h2, finish, List.append_nil] at so_eq
  unfold core_rs.psbt.check_inputs
  step as ⟨ir, hir⟩
  simp only [core_rs.fields_v2.Locks.new, Std.bind_ok]
  step with V2.inputs_loop {start := 0#usize, «end» := hd.inputs} hd.fallback ir _ ins
    (by simpa using gi.1) gi.2 (hir.trans si_eq) as ⟨r, ih⟩
  rcases r with lock | err
  swap
  · question_mark
    intro p t v _ e
    obtain ⟨eq, _, _, a, last, ha, _, _, _, rel, _, fold, choice⟩ := known p t v e
    rw [eq, h] at ha
    obtain rfl := Option.some.inj ha
    rw [(inputs p t v e).1] at ih
    exact ih t.inputs t.lockTime ⟨rel, last, fold, choice⟩
  question_mark
  obtain ⟨is, ⟨irel, last, fold, choice⟩, igood⟩ := ih
  unfold core_rs.psbt.check_outputs
  step as ⟨orr, hor⟩
  step with V2.outputs_loop {start := 0#usize, «end» := hd.outputs} orr outs
    (by simpa using go.1) go.2 (hor.trans so_eq) as ⟨r, oh⟩
  rcases r with u | err
  swap
  · question_mark
    intro p t v _ e
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rel, _⟩ := known p t v e
    rw [(outputs p t v e).1] at oh
    exact oh t.outputs rel
  question_mark
  obtain ⟨os, orel, ogood⟩ := oh
  simp only [core_rs.unsigned.UnsignedTransaction.from_maps, Std.bind_ok, WP.spec_ok]
  have ni : hd.inputs.val = is.length := gi.1.symm.trans irel.length_eq
  have no : hd.outputs.val = os.length := go.1.symm.trans (List.Forall₂.length_eq orel)
  obtain ⟨pos, bi, _, bo⟩ := V2.bounds h
  simp only [V2.headerValue, ni, no] at pos bi bo
  let t : Spec.Transaction := ⟨hd.version.val, is, os, lock.val⟩
  have fits : t.Fits := by
    unfold t
    unfold maxInputs at bi
    unfold maxOutputs at bo
    refine ⟨?_, ?_, List.ne_nil_of_length_pos pos, ?_, ?_, fun i hi => (igood i hi).1, ogood⟩ <;>
      simp only <;> scalar_tac
  have unsigned : t.Unsigned := ⟨fun i hi => (igood i hi).2, bi, bo⟩
  refine ⟨⟨g, ins, outs⟩, t, ⟨hhead, ⟨rfl, ni, ?_, no, ?_, rfl, fits, unsigned⟩, si_eq, so_eq,
    ⟨fg, fun m hm => (gi.2 m hm).1, fun m hm => (go.2 m hm).1, fits, unsigned,
      gi.1.trans ni, go.1.trans no, .inr ⟨version, V2.headerValue hd, last, h, rfl, ni, no,
        irel, orel, fold, choice⟩⟩,
    ⟨sg, fun m hm => (gi.2 m hm).2, fun m hm => (go.2 m hm).2⟩⟩, ?_⟩
  · simp only [Rows, ↓reduceIte]
    exact ⟨ins, si_eq, gi.2, irel⟩
  · simp only [Rows, ↓reduceIte]
    exact ⟨outs, so_eq, go.2, orel⟩
  · rw [bytes, h1, h2, finish]
    simp only [Psbt.bytes, List.append_assoc, List.append_nil]

theorem psbt_parse_spec (file : Slice U8) :
    core_rs.psbt.Psbt.parse file ⦃ r =>
      match r with
      | .Ok r => ∃ p t, IsFile r p t ∧ p.bytes = Meaning.bytes file.val
      | .Err _ => ∀ (p : Psbt) t, p.For t → p.Small → p.bytes ≠ Meaning.bytes file.val ⦄ := by
  unfold core_rs.psbt.Psbt.parse
  step as ⟨ r0, h0 ⟩
  -- `known` follows the reader: what is left of any file that the bytes could be.
  have known : ∀ (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = left r0),
      left r0 = magic ++ (p.global.bytes ++ (p.inputs.flatMap Map.bytes ++
        p.outputs.flatMap Map.bytes)) := by
    intro p t _ e
    simp only [← e, Psbt.bytes, List.append_assoc]
  rw [← h0]
  step as ⟨ r, r1, h1 ⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun p t v small e => h1 _ (known p t v e)
  question_mark
  replace known := fun (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = left r0) =>
    List.append_cancel_left (h1.symm.trans (known p t v e))
  step as ⟨ global, h_global ⟩
  step as ⟨ r, r2, h2 ⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun p t v small e => h2 _ _ ⟨ v.global, small.global ⟩ (known p t v e)
  question_mark
  obtain ⟨ g, ⟨ fg, sg ⟩, h2 ⟩ := h2
  replace known := fun (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = left r0) =>
    unique_map _ _ _ _ fg v.global (h2.symm.trans (known p t v e))
  have version_is : core_rs.psbt.VERSION.val = globalVersion := by
    simp [core_rs.psbt.VERSION, globalVersion]
  have unsigned_is : core_rs.psbt.UNSIGNED_TX.val = globalUnsignedTx := by
    simp [core_rs.psbt.UNSIGNED_TX, globalUnsignedTx]
  have version_or : ∀ v, g.Has globalVersion v → Version0 v →
      g.Has globalVersion none ∨ g.Has globalVersion (some (littleEndian 4 0)) := by
    rintro v h (rfl | rfl)
    · exact .inl h
    · exact .inr h
  have version_of : (g.Has globalVersion none ∨ g.Has globalVersion (some (littleEndian 4 0))) →
      ∃ v, g.Has globalVersion v ∧ Version0 v := by
    rintro (h | h)
    · exact ⟨ _, h, .inl rfl ⟩
    · exact ⟨ _, h, .inr rfl ⟩
  step with find_spec global _ g (left r2) fg (h_global.trans h2) as ⟨ r, h3 ⟩
  rw [version_is] at h3
  rcases r with version | e
  swap
  · question_mark
    intro p t v _ e
    rcases v.format with zero | two
    · have hv := zero.version
      rw [← (known p t v e).1] at hv
      obtain ⟨v, h, -⟩ := version_of hv
      exact h3 v h
    · exact h3 _ (by rw [(known p t v e).1]; exact two.1)
  question_mark
  simp only at h3
  step with is_two version as ⟨b, hb⟩
  split
  · rename_i yes
    step with since_spec r2 file (magic ++ g.bytes)
      (by rw [← h0, h1, h2, List.append_assoc]) as ⟨head, hhead⟩
    rw [hb.mp yes] at h3
    rw [h0]
    exact parse_two file head global r2 g fg sg h3 hhead (h_global.trans h2) (by rw [← h0, h1, h2])
  rename_i no
  have zero (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = left r0) :
      p.Version0 t := by
    apply v.format.resolve_right
    intro two
    exact no (hb.mpr (has_unique h3 (by rw [(known p t v e).1]; exact two.1)))
  step as ⟨ r, h4 ⟩
  rcases r with u | e
  swap
  · question_mark
    intro p t v _ e
    have hv := (zero p t v e).version
    rw [← (known p t v e).1] at hv
    obtain ⟨ v, h, hv ⟩ := version_of hv
    rw [has_unique h3 h] at h4
    exact h4 hv
  question_mark
  step with find_spec global _ g (left r2) fg (h_global.trans h2) as ⟨ r, h5 ⟩
  rw [unsigned_is] at h5
  have has_tx : ∀ (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = left r0),
      g.Has globalUnsignedTx (some t.bytes) := by
    intro p t v e
    have h := (zero p t v e).transaction
    rwa [← (known p t v e).1] at h
  rcases r with (_ | bytes) | e
  · question_mark
    intro p t v _ e
    have := has_unique h5 (has_tx p t v e)
    simp at this
  swap
  · question_mark
    exact fun p t v small e => h5 _ (has_tx p t v e)
  question_mark
  step as ⟨ r, h6 ⟩
  have same_tx : ∀ (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = left r0),
      t.bytes = Meaning.bytes bytes.val := by
    intro p t v e
    have := has_unique h5 (has_tx p t v e)
    simpa using this.symm
  rcases r with tx | e
  swap
  · question_mark
    exact fun p t v small e => h6 t v.fits v.unsigned (same_tx p t v e)
  question_mark
  obtain ⟨ t0, st, h6 ⟩ := h6
  replace same_tx : ∀ (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = left r0),
      t0 = t := fun p t v e => encodes_unique ⟨ st.fits, h6 ⟩ ⟨ v.fits, same_tx p t v e ⟩
  step with since_spec r2 file (magic ++ g.bytes)
    (by rw [← h0, h1, h2, List.append_assoc]) as ⟨ head, h_head ⟩
  step as ⟨ start, h_start ⟩
  simp only [core_rs.unsigned.UnsignedTransaction.impl.input_count,
    core_rs.unsigned.UnsignedTransaction.impl.output_count, Std.bind_ok]
  step as ⟨ r, r3, h7 ⟩
  rw [st.input_count] at h7
  rcases r with u | e
  swap
  · question_mark
    intro p t v small e
    obtain rfl := same_tx p t v e
    exact h7 _ _ ⟨ v.inputMaps, fun m hm => ⟨ v.inputs m hm, small.inputs m hm ⟩ ⟩ (known p _ v e).2
  question_mark
  obtain ⟨ is, gi, h7 ⟩ := h7
  have global_known := known
  replace known : ∀ (p : Psbt) (t : Spec.Transaction) (v : p.For t) (e : p.bytes = left r0),
      left r3 = p.outputs.flatMap Map.bytes := by
    intro p t v e
    obtain rfl := same_tx p t v e
    exact (unique_many unique_map _ _ _ _ _ ⟨ gi.1, fun m hm => (gi.2 m hm).1 ⟩ ⟨ v.inputMaps, v.inputs ⟩
      (h7.symm.trans (known p _ v e).2)).2
  step with since_spec r3 start _ (h_start.trans h7) as ⟨ inputs, h_inputs ⟩
  step as ⟨ outputs, h_outputs ⟩
  step as ⟨ r, r4, h8 ⟩
  rw [st.output_count] at h8
  rcases r with u | e
  swap
  · question_mark
    intro p t v small e
    obtain rfl := same_tx p t v e
    exact h8 _ [] ⟨ v.outputMaps, fun m hm => ⟨ v.outputs m hm, small.outputs m hm ⟩ ⟩ (by rw [List.append_nil]; exact known p _ v e)
  question_mark
  obtain ⟨ os, go, h8 ⟩ := h8
  step as ⟨ r, h9 ⟩
  rcases r with u | e
  swap
  · question_mark
    intro p t v small e
    obtain rfl := same_tx p t v e
    exact h9 (unique_many unique_map _ _ _ _ _ ⟨ go.1, fun m hm => (go.2 m hm).1 ⟩ ⟨ v.outputMaps, v.outputs ⟩
      (h8.symm.trans ((known p _ v e).trans (List.append_nil _).symm))).2
  question_mark
  have same : ∀ (p : Psbt) (t : Spec.Transaction), p.For t → p.bytes = left r0 →
      p = ⟨g, is, os⟩ := by
    intro p t v e
    obtain rfl := same_tx p t v e
    obtain ⟨hg, hi⟩ := global_known p _ v e
    obtain ⟨hi, ho⟩ := unique_many unique_map _ _ _ _ _ ⟨gi.1, fun m hm => (gi.2 m hm).1⟩
      ⟨v.inputMaps, v.inputs⟩ (h7.symm.trans hi)
    have ho' := (unique_many unique_map _ _ _ _ _ ⟨go.1, fun m hm => (go.2 m hm).1⟩
      ⟨v.outputMaps, v.outputs⟩ (h8.symm.trans (ho.trans (List.append_nil _).symm))).1
    rw [hg, hi, ho']
  step with check_v0_spec global 1#usize 2#u64 6#u64 [g] (left r2) rfl
    (by simpa [Fields] using fg.1) (by simpa using h_global.trans h2) as ⟨ r, vg ⟩
  rcases r with u | e
  swap
  · question_mark
    intro p t v _ e
    rw [← show p.global = g from congrArg Psbt.global (same p t v e)] at vg
    exact vg (by simpa using (zero p t v e).globalTypes)
  question_mark
  step with check_v0_spec inputs tx.input_count 14#u64 18#u64 is [] (gi.1.trans st.input_count.symm)
    (fun m hm => (gi.2 m hm).1.1) (by simpa using h_inputs) as ⟨ r, vi ⟩
  rcases r with u | e
  swap
  · question_mark
    intro p t v _ e
    have := (zero p t v e).inputTypes
    rw [same p t v e] at this
    exact vi this
  question_mark
  step with check_v0_spec outputs tx.output_count 3#u64 4#u64 os [] (go.1.trans st.output_count.symm)
    (fun m hm => (go.2 m hm).1.1) (by rw [h_outputs, h8, h9]) as ⟨ r, vo ⟩
  rcases r with u | e
  swap
  · question_mark
    intro p t v _ e
    have := (zero p t v e).outputTypes
    rw [same p t v e] at this
    exact vo this
  question_mark
  refine ⟨ ⟨ g, is, os ⟩, t0, ⟨ h_head, st, h_inputs, ?_, ?_,
    ⟨ sg, fun m hm => (gi.2 m hm).2, fun m hm => (go.2 m hm).2 ⟩ ⟩, ?_ ⟩
  · rw [h_outputs, h8, h9, List.append_nil]
  · exact ⟨ fg, fun m hm => (gi.2 m hm).1, fun m hm => (go.2 m hm).1, st.fits, st.unsigned,
      gi.1, go.1, .inl ⟨version_or _ h3 h4, by rw [h6]; exact h5, vg g (by simp), vi, vo⟩ ⟩
  · rw [h1, h2, h7, h8, h9]
    simp only [Psbt.bytes, List.append_assoc, List.append_nil]

/-! ## The map of one input or output -/

@[step]
theorem input_map_spec (file : core_rs.psbt.Psbt) (i : Usize) (p : Psbt) (t : Spec.Transaction)
    (h : IsFile file p t) :
    core_rs.psbt.Psbt.input_map file i ⦃ r =>
      match r with
      | .Ok map => ∃ m tail, p.inputs[i.val]? = some m ∧ m.Fits ∧
          Meaning.bytes map.val = m.bytes ++ tail
      | .Err _ => p.inputs.length ≤ i.val ⦄ := by
  unfold core_rs.psbt.Psbt.input_map
  have count := h.transaction.input_count
  have maps := h.valid.inputMaps
  simp only [core_rs.unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  split
  · simp only [WP.spec_ok]; scalar_tac
  have lt : i.val < p.inputs.length := by scalar_tac
  apply WP.spec_mono (skip_maps_spec file.inputs i _ (fun m hm => ⟨ h.valid.inputs m hm, h.small.inputs m hm ⟩)
    h.inputs lt)
  rintro r ⟨ rest, tail, rfl, f, e ⟩
  exact ⟨ _, tail, List.getElem?_eq_getElem lt, f, e ⟩

@[step]
theorem output_map_spec (file : core_rs.psbt.Psbt) (i : Usize) (p : Psbt) (t : Spec.Transaction)
    (h : IsFile file p t) :
    core_rs.psbt.Psbt.output_map file i ⦃ r =>
      match r with
      | .Ok map => ∃ m tail, p.outputs[i.val]? = some m ∧ m.Fits ∧
          Meaning.bytes map.val = m.bytes ++ tail
      | .Err _ => p.outputs.length ≤ i.val ⦄ := by
  unfold core_rs.psbt.Psbt.output_map
  have count := h.transaction.output_count
  have maps := h.valid.outputMaps
  simp only [core_rs.unsigned.UnsignedTransaction.impl.output_count, Std.bind_ok]
  split
  · simp only [WP.spec_ok]; scalar_tac
  have lt : i.val < p.outputs.length := by scalar_tac
  apply WP.spec_mono (skip_maps_spec file.outputs i _ (fun m hm => ⟨ h.valid.outputs m hm, h.small.outputs m hm ⟩)
    h.outputs lt)
  rintro r ⟨ rest, tail, rfl, f, e ⟩
  exact ⟨ _, tail, List.getElem?_eq_getElem lt, f, e ⟩

theorem same_rows {α : Type} {read : Map → Option α} {ms : List Map} {xs ys : List α}
    (a : List.Forall₂ (fun m x => read m = some x) ms xs)
    (b : List.Forall₂ (fun m x => read m = some x) ms ys) : xs = ys := by
  induction a generalizing ys with
  | nil => cases b; rfl
  | cons h _ ih =>
    cases b with
    | cons h' t => rw [Option.some.inj (h.symm.trans h'), ih t]

/-- The bytes of a file determine it, and the transaction that it is for. -/
theorem psbt_unique {bytes : List UInt8} {p p' : Psbt} {t t' : Spec.Transaction}
    (h : EncodesPsbt bytes p t) (h' : EncodesPsbt bytes p' t') : p = p' ∧ t = t' := by
  obtain ⟨ v, e ⟩ := h
  obtain ⟨ v', e' ⟩ := h'
  have e := e.trans e'.symm
  simp only [Psbt.bytes, List.append_assoc] at e
  obtain ⟨ hg, e1 ⟩ := unique_map _ _ _ _ v.global v'.global (List.append_cancel_left e)
  have same (ni : t.inputs.length = t'.inputs.length) (no : t.outputs.length = t'.outputs.length) :
      p = p' := by
    obtain ⟨hi, e2⟩ := unique_many unique_map _ _ _ _ _ ⟨v.inputMaps.trans ni, v.inputs⟩
      ⟨v'.inputMaps, v'.inputs⟩ e1
    have ho := (unique_many unique_map _ _ _ [] [] ⟨v.outputMaps.trans no, v.outputs⟩
      ⟨v'.outputMaps, v'.outputs⟩ (by simpa using e2)).1
    cases p; cases p'; congr
  rcases v.format with zero | two <;> rcases v'.format with zero' | two'
  · have h := zero.transaction
    rw [hg] at h
    have := has_unique h zero'.transaction
    have ht : t = t' := encodes_unique ⟨v.fits, by simpa using this⟩ ⟨v'.fits, rfl⟩
    subst t'
    exact ⟨same rfl rfl, rfl⟩
  · exact False.elim (version_disjoint zero (by rw [hg]; exact two'.1))
  · exact False.elim (version_disjoint zero' (by rw [← hg]; exact two.1))
  · obtain ⟨_, g, s, h, hv, ni, no, hi, ho, f, l⟩ := two
    obtain ⟨_, g', s', h', hv', ni', no', hi', ho', f', l'⟩ := two'
    rw [hg, h'] at h
    obtain rfl := Option.some.inj h
    have eq := same (ni.symm.trans ni') (no.symm.trans no')
    subst p'
    obtain rfl := Option.some.inj (f.symm.trans f')
    have i := same_rows hi hi'
    have o := same_rows ho ho'
    have lock := Option.some.inj (l.symm.trans l')
    have ver := hv.symm.trans hv'
    cases t; cases t'; exact ⟨rfl, by congr⟩

end Proofs
