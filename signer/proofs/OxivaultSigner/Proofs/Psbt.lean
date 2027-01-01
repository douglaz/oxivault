import OxivaultSigner.Proofs.Equal
import OxivaultSigner.Proofs.Unsigned
import OxivaultSigner.Spec.Psbt

/-!
# PSBT files

The parser accepts exactly the files of the specification, and looking up a field finds what the
file has.
-/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader psbt.Pair)

namespace Proofs

open Spec

/-! ## The format can be read in only one way -/

theorem unique_pair : Unique Pair.Fits Pair.bytes := by
  rintro ⟨ t, d, v ⟩ ⟨ t', d', v' ⟩ r s ⟨ h1, h2, h3 ⟩ ⟨ k1, k2, k3 ⟩ h
  simp only [Pair.bytes, List.append_assoc] at h
  obtain ⟨ e, h' ⟩ := unique_script _ _ _ _ h2 k2 h
  obtain ⟨ rfl, h'' ⟩ := unique_script _ _ _ _ h3 k3 h'
  obtain ⟨ rfl, rfl ⟩ := unique_compactSize _ _ _ _ h1 k1 e
  exact ⟨ rfl, h'' ⟩

theorem compactSize_ne_nil (n : Nat) : compactSize n ≠ [] := by
  unfold compactSize
  split_ifs <;> simp [littleEndian]

/-- The end of a map is not the start of a field. -/
theorem end_not_pair {p : Pair} (h : p.Fits) (r s : List UInt8) : 0x00 :: r ≠ p.bytes ++ s := by
  intro e
  rw [Pair.bytes, List.append_assoc] at e
  have zero : 0x00 :: r = scriptBytes [] ++ r := by
    simp [scriptBytes, compactSize, littleEndian]
  have := (unique_script _ _ _ _ (by simp) h.2.1 (zero.symm.trans e)).1
  simp only [Pair.key, List.nil_eq, List.append_eq_nil_iff] at this
  exact compactSize_ne_nil _ this.1

/-- All fields of the map fit. Its keys may repeat. -/
def Fields (m : Map) : Prop := ∀ p ∈ m, p.Fits

theorem map_cons (p : Pair) (m : Map) (tail : List UInt8) :
    Map.bytes (p :: m) ++ tail = p.bytes ++ (Map.bytes m ++ tail) := by
  simp [Map.bytes]

theorem map_nil (tail : List UInt8) : Map.bytes [] ++ tail = 0x00 :: tail := rfl

theorem unique_fields : Unique Fields Map.bytes := by
  intro a b r s ha hb h
  induction a generalizing b with
  | nil =>
    rcases b with _ | ⟨ q, b ⟩
    · simpa [Map.bytes] using h
    · rw [map_nil, map_cons] at h
      exact absurd h (end_not_pair (hb q (by simp)) _ _)
  | cons p a ih =>
    rcases b with _ | ⟨ q, b ⟩
    · rw [map_nil, map_cons] at h
      exact absurd h.symm (end_not_pair (ha p (by simp)) _ _)
    · rw [map_cons, map_cons] at h
      obtain ⟨ rfl, h1 ⟩ := unique_pair _ _ _ _ (ha p (by simp)) (hb q (by simp)) h
      obtain ⟨ rfl, h2 ⟩ := ih b (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) h1
      exact ⟨ rfl, h2 ⟩

theorem unique_map : Unique Map.Fits Map.bytes :=
  fun a b r s ha hb => unique_fields a b r s ha.1 hb.1

/-! ## One field -/

/-- What a field read by the Rust code stands for. -/
def pair (p : psbt.Pair) : Pair :=
  { type := p.kind.val, data := Meaning.bytes p.data.val, value := Meaning.bytes p.value.val }

@[step]
theorem read_pair_spec (reader : wire.Reader) :
    core_rs.psbt.read_pair reader ⦃ r after =>
      match r with
      | .Ok none => left reader = 0x00 :: left after
      | .Ok (some p) => (pair p).Fits ∧ Meaning.bytes p.key.val = (pair p).key ∧
          left reader = (pair p).bytes ++ left after
      | .Err _ => (∀ tail, left reader ≠ 0x00 :: tail) ∧
          ∀ (p : Pair) tail, p.Fits → left reader ≠ p.bytes ++ tail ⦄ := by
  unfold core_rs.psbt.read_pair
  have zero : ∀ tail : List UInt8, 0x00 :: tail = scriptBytes [] ++ tail := by
    intro tail; simp [scriptBytes, compactSize, littleEndian]
  step as ⟨ r, r1, h1 ⟩
  rcases r with key | e
  swap
  · question_mark
    refine ⟨ fun tail e => h1 [] tail (by simp) (e.trans (zero _)), fun p tail f e => ?_ ⟩
    rw [Pair.bytes, List.append_assoc] at e
    exact h1 _ _ f.2.1 e
  question_mark
  obtain ⟨ g1, h1 ⟩ := h1
  step as ⟨ empty, h_empty ⟩
  split
  · have : key.val = [] := by simp_all
    simp only [WP.spec_ok, WP.uncurry'_pair]
    rw [h1, zero]; simp only [this]; rfl
  rename_i some_key
  have not_end : ∀ tail, left reader ≠ 0x00 :: tail := by
    intro tail e
    have := (unique_script _ _ _ _ g1 (by simp) (h1.symm.trans (e.trans (zero _)))).1
    simp_all [Meaning.bytes]
  have known : ∀ (p : Pair) tail, p.Fits → left reader = p.bytes ++ tail →
      Meaning.bytes key.val = p.key ∧ left r1 = scriptBytes p.value ++ tail := by
    intro p tail f e
    rw [Pair.bytes, List.append_assoc] at e
    exact unique_script _ _ _ _ g1 f.2.1 (h1.symm.trans e)
  step as ⟨ inside, h_inside ⟩
  step as ⟨ r, inside1, h2 ⟩
  rcases r with kind | e
  swap
  · question_mark
    exact ⟨ not_end, fun p tail f e => h2 _ _ f.1 (h_inside.trans (known p tail f e).1) ⟩
  question_mark
  obtain ⟨ g2, h2 ⟩ := h2
  step as ⟨ data, h_data ⟩
  step as ⟨ r, r2, h3 ⟩
  rcases r with value | e
  swap
  · question_mark
    exact ⟨ not_end, fun p tail f e => h3 _ _ f.2.2 (known p tail f e).2 ⟩
  question_mark
  obtain ⟨ g3, h3 ⟩ := h3
  have hk : Meaning.bytes key.val = compactSize kind.val ++ Meaning.bytes data.val := by
    rw [h_data, ← h_inside, h2]
  refine ⟨ ⟨ g2, ?_, g3 ⟩, hk, ?_ ⟩
  · show (compactSize kind.val ++ Meaning.bytes data.val).length < _
    rw [← hk]; exact g1
  · show _ = scriptBytes (compactSize kind.val ++ Meaning.bytes data.val) ++ _ ++ _
    rw [← hk, h1, h3, List.append_assoc]
    rfl

/-- The next field of a map that is known to be there. -/
theorem next_pair_spec (reader : wire.Reader) (m : Map) (tail : List UInt8) (f : Fields m)
    (h : left reader = Map.bytes m ++ tail) :
    core_rs.psbt.read_pair reader ⦃ r after =>
      (m = [] ∧ r = .Ok none ∧ left after = tail) ∨
      ∃ p m', m = pair p :: m' ∧ r = .Ok (some p) ∧ Meaning.bytes p.key.val = (pair p).key ∧
        Fields m' ∧ left after = Map.bytes m' ++ tail ⦄ := by
  apply WP.spec_mono (read_pair_spec reader)
  rintro ⟨ r, after ⟩ h1
  simp only [WP.uncurry'_pair] at h1 ⊢
  rcases m with _ | ⟨ p, m ⟩
  · rw [map_nil] at h
    rcases r with (_ | q) | e
    · exact .inl ⟨ rfl, rfl, (List.cons.inj (h1.symm.trans h)).2 ⟩
    · exact absurd (h.symm.trans h1.2.2) (end_not_pair h1.1 _ _)
    · exact absurd h (h1.1 _)
  · rw [map_cons] at h
    have fp := f p (by simp)
    rcases r with (_ | q) | e
    · exact absurd (h1.symm.trans h) (end_not_pair fp _ _)
    · obtain ⟨ e, h ⟩ := unique_pair _ _ _ _ h1.1 fp (h1.2.2.symm.trans h)
      exact .inr ⟨ q, m, by rw [e], rfl, h1.2.1, fun x hx => f x (by simp [hx]), h ⟩
    · exact absurd h (h1.2 _ _ fp)

theorem pair_shorter {reader after : wire.Reader} {p : Pair}
    (h : left reader = p.bytes ++ left after) : (left after).length < (left reader).length := by
  rw [h, Pair.bytes, scriptBytes]
  have : 0 < (compactSize p.key.length).length := List.length_pos_iff.mpr (compactSize_ne_nil _)
  simp only [List.length_append]
  omega

/-! ## A whole map -/

/-- The rest of a map after its first field. -/
theorem fields_tail {b s : List UInt8} {p : Pair} (fp : p.Fits) (h : b = p.bytes ++ s) {m : Map}
    {tail : List UInt8} (f : Fields m) (e : b = Map.bytes m ++ tail) :
    ∃ m', m = p :: m' ∧ Fields m' ∧ s = Map.bytes m' ++ tail := by
  rcases m with _ | ⟨ q, m ⟩
  · rw [map_nil] at e
    exact absurd (e.symm.trans h) (end_not_pair fp _ _)
  · rw [map_cons] at e
    obtain ⟨ rfl, e' ⟩ := unique_pair _ _ _ _ fp (f q (by simp)) (h.symm.trans e)
    exact ⟨ m, rfl, fun x hx => f x (by simp [hx]), e' ⟩

/-- Nothing but the empty map starts with its end. -/
theorem fields_end {b s : List UInt8} (h : b = 0x00 :: s) {m : Map} {tail : List UInt8}
    (f : Fields m) (e : b = Map.bytes m ++ tail) : m = [] ∧ s = tail := by
  rcases m with _ | ⟨ q, m ⟩
  · exact ⟨ rfl, (List.cons.inj (h.symm.trans e)).2 ⟩
  · rw [map_cons] at e
    exact absurd (h.symm.trans e) (end_not_pair (f q (by simp)) _ _)

theorem no_fields {b : List UInt8} (h0 : ∀ tail, b ≠ 0x00 :: tail)
    (h1 : ∀ p tail, p.Fits → b ≠ Pair.bytes p ++ tail) (m : Map) (tail : List UInt8)
    (f : Fields m) : b ≠ Map.bytes m ++ tail := by
  rcases m with _ | ⟨ q, m ⟩
  · exact h0 tail
  · rw [map_cons]; exact h1 q _ (f q (by simp))

/-- Whether the map at the start of `b` has the key, for any `b`. -/
def Search (key b : List UInt8) (r : core.result.Result Bool refusal.Refusal) : Prop :=
  match r with
  | .Ok true => ∀ m tail, Fields m → b = Map.bytes m ++ tail → ∃ p ∈ m, p.key = key
  | .Ok false => ∃ m tail, Fields m ∧ b = Map.bytes m ++ tail ∧ ∀ p ∈ m, p.key ≠ key
  | .Err _ => ∀ m tail, Fields m → b ≠ Map.bytes m ++ tail

theorem has_key_loop_spec (key : Slice U8) (reader : wire.Reader) :
    core_rs.psbt.has_key_loop key reader ⦃ r => Search (Meaning.bytes key.val) (left reader) r ⦄ := by
  unfold core_rs.psbt.has_key_loop
  step as ⟨ r, r1, h1 ⟩
  rcases r with (_ | p) | e
  · question_mark
    exact ⟨ [], left r1, by simp [Fields], h1, by simp ⟩
  · question_mark
    obtain ⟨ g1, k1, h1 ⟩ := h1
    have := pair_shorter h1
    step as ⟨ same, h_same ⟩
    rw [k1] at h_same
    split
    · rename_i yes
      simp only [WP.spec_ok]
      intro m tail f e
      obtain ⟨ m', rfl, - ⟩ := fields_tail g1 h1 f e
      exact ⟨ _, by simp, h_same.mp yes ⟩
    · rename_i no
      apply WP.spec_mono (has_key_loop_spec key r1)
      rintro ((_ | _) | e) h2
      · obtain ⟨ m, tail, f, h2, n ⟩ := h2
        refine ⟨ pair p :: m, tail, by simpa [Fields] using ⟨ g1, f ⟩, by rw [h1, h2, map_cons], ?_ ⟩
        simpa using ⟨ fun h => no (h_same.mpr h), n ⟩
      · intro m tail f e
        obtain ⟨ m', rfl, f', e' ⟩ := fields_tail g1 h1 f e
        obtain ⟨ q, hq, k ⟩ := h2 m' tail f' e'
        exact ⟨ q, by simp [hq], k ⟩
      · intro m tail f e
        obtain ⟨ m', rfl, f', e' ⟩ := fields_tail g1 h1 f e
        exact h2 m' tail f' e'
  · question_mark
    exact no_fields h1.1 h1.2
termination_by (left reader).length

@[step]
theorem has_key_spec (map key : Slice U8) :
    core_rs.psbt.has_key map key ⦃ r =>
      Search (Meaning.bytes key.val) (Meaning.bytes map.val) r ⦄ := by
  unfold core_rs.psbt.has_key
  step as ⟨ reader, h ⟩
  rw [← h]
  exact has_key_loop_spec key reader

/-- What skipping a map accepts, after `count` fields of it: it does not compare the keys. -/
def Short (count : Nat) (m : Map) : Prop := Fields m ∧ count + m.length ≤ maxFields

theorem unique_short : Unique (Short 0) Map.bytes :=
  fun a b r s ha hb => unique_fields a b r s ha.1 hb.1

/-- What the signer takes as a map. -/
def SmallMap (m : Map) : Prop := m.Fits ∧ m.length ≤ maxFields

theorem unique_small : Unique SmallMap Map.bytes :=
  fun a b r s ha hb => unique_map a b r s ha.1 hb.1

theorem short {m : Map} (f : SmallMap m) : Short 0 m := ⟨ f.1.1, by simpa using f.2 ⟩

theorem skip_map_loop_spec (reader : wire.Reader) (count : Usize) (le : count.val ≤ maxFields) :
    core_rs.psbt.skip_map_loop reader count ⦃ r after =>
      Skips (Short count.val) Map.bytes reader r after ⦄ := by
  have max : core_rs.psbt.MAX_FIELDS.val = maxFields := by simp [core_rs.psbt.MAX_FIELDS, maxFields]
  unfold core_rs.psbt.skip_map_loop
  step as ⟨ r, r1, h1 ⟩
  rcases r with (_ | p) | e
  · question_mark
    exact ⟨ [], ⟨ by simp [Fields], by simpa using le ⟩, h1 ⟩
  · question_mark
    obtain ⟨ g1, k1, h1 ⟩ := h1
    have := pair_shorter h1
    split
    · rename_i full
      simp only [WP.spec_ok, WP.uncurry'_pair]
      intro m tail f e
      obtain ⟨ m', rfl, - ⟩ := fields_tail g1 h1 f.1 e
      have h := f.2
      rw [full, max, List.length_cons] at h
      omega
    · rename_i room
      have room : count.val ≠ core_rs.psbt.MAX_FIELDS.val := fun h => room (by scalar_tac)
      have small : maxFields < 1000 := by simp [maxFields]
      step as ⟨ count1, h2 ⟩
      apply WP.spec_mono (skip_map_loop_spec r1 count1 (by omega))
      rintro ⟨ r, after ⟩ h3
      rcases r with u | e
      · obtain ⟨ m, f, h3 ⟩ := h3
        refine ⟨ pair p :: m, ⟨ by simpa [Fields] using ⟨ g1, f.1 ⟩, ?_ ⟩, ?_ ⟩
        · have := f.2; rw [List.length_cons]; omega
        · rw [h1, map_cons]; exact congrArg _ h3
      · intro m tail f e
        obtain ⟨ m', rfl, f', e' ⟩ := fields_tail g1 h1 f.1 e
        exact h3 m' tail ⟨ f', by have := f.2; rw [List.length_cons] at this; omega ⟩ e'
  · question_mark
    exact fun m tail f => no_fields h1.1 h1.2 m tail f.1
termination_by (left reader).length

@[step]
theorem skip_map_spec (reader : wire.Reader) :
    core_rs.psbt.skip_map reader ⦃ r after => Skips (Short 0) Map.bytes reader r after ⦄ :=
  skip_map_loop_spec reader 0#usize (by simp)

theorem refuse_double_keys_loop_spec (s : Slice U8) (m : Map) (tail : List UInt8) (f : Fields m)
    (h : Meaning.bytes s.val = Map.bytes m ++ tail) :
    core_rs.psbt.refuse_double_keys_loop s ⦃ r =>
      match r with
      | .Ok _ => (m.map Pair.key).Nodup
      | .Err _ => ¬ (m.map Pair.key).Nodup ⦄ := by
  unfold core_rs.psbt.refuse_double_keys_loop
  step with next_pair_spec ⟨ s ⟩ m tail f h as ⟨ r, r1, h1 ⟩
  rcases h1 with ⟨ rfl, rfl, - ⟩ | ⟨ p, m, rfl, rfl, k1, f', h1 ⟩
  · question_mark
    simp
  · question_mark
    step as ⟨ rest, h_rest ⟩
    step as ⟨ r, h2 ⟩
    rw [k1, h_rest] at h2
    rw [List.map_cons, List.nodup_cons]
    have among : (pair p).key ∈ m.map Pair.key ↔ ∃ q ∈ m, q.key = (pair p).key := List.mem_map
    rcases r with (_ | _) | e
    · question_mark
      obtain ⟨ m', tail', g, h2, n ⟩ := h2
      obtain ⟨ rfl, - ⟩ := unique_fields _ _ _ _ f' g (h1.symm.trans h2)
      simp only [Bool.false_eq_true, ite_false]
      apply WP.spec_mono (refuse_double_keys_loop_spec r1.rest m tail f' h1)
      have fresh : (pair p).key ∉ m.map Pair.key := fun h => by
        obtain ⟨ q, hq, k ⟩ := among.mp h
        exact n q hq k
      rintro (u | e) h3
      · exact ⟨ fresh, h3 ⟩
      · exact fun h => h3 h.2
    · question_mark
      simp only [ite_true, WP.spec_ok]
      exact fun h => h.1 (among.mpr (h2 m tail f' h1))
    · question_mark
      exact absurd h1 (h2 m tail f')
termination_by m.length

@[step]
theorem read_map_spec (reader : wire.Reader) :
    core_rs.psbt.read_map reader ⦃ r after => Skips SmallMap Map.bytes reader r after ⦄ := by
  unfold core_rs.psbt.read_map
  step as ⟨ map, h_map ⟩
  step as ⟨ r, r1, h1 ⟩
  rcases r with u | e
  · question_mark
    obtain ⟨ m, f, h1 ⟩ := h1
    unfold core_rs.psbt.refuse_double_keys
    step as ⟨ r2, h2 ⟩
    step with refuse_double_keys_loop_spec r2.rest m (left r1) f.1 (h2.trans (h_map.trans h1))
      as ⟨ r, h3 ⟩
    rcases r with u | e
    · exact ⟨ m, ⟨ ⟨ f.1, h3 ⟩, by simpa using f.2 ⟩, h1 ⟩
    · intro m' tail f' e
      obtain ⟨ rfl, - ⟩ := unique_fields _ _ _ _ f.1 f'.1.1 (h1.symm.trans e)
      exact h3 f'.1.2
  · question_mark
    exact fun m tail f => h1 m tail (short f)

/-- The two passes agree with the unrestricted map reader exactly when any well-formed
map at the start of the slice fits the field limit. Malformed maps still fail. -/
theorem read_map_loop_spec (s : Slice U8) :
    core_rs.psbt.read_map ⟨ s ⟩ ⦃ r after =>
      Skips Map.Fits Map.bytes ⟨ s ⟩ r after ↔
        ∀ (m : Map) tail, m.Fits → left ⟨ s ⟩ = m.bytes ++ tail → m.length ≤ maxFields ⦄ := by
  apply WP.spec_mono (read_map_spec ⟨ s ⟩)
  rintro ⟨ r, after ⟩ h
  rcases r with u | e
  · obtain ⟨ m, ⟨ fits, small ⟩, eq ⟩ := h
    constructor
    · intro _ other tail valid written
      obtain ⟨ rfl, - ⟩ := unique_map _ _ _ _ fits valid (eq.symm.trans written)
      exact small
    · exact fun _ => ⟨ m, fits, eq ⟩
  · constructor
    · intro refused m tail fits written
      exact absurd written (refused m tail fits)
    · intro small m tail fits written
      exact h m tail ⟨ fits, small m tail fits written ⟩ written

@[step]
theorem read_maps_loop_spec (iter : core.ops.range.Range Usize) (reader : wire.Reader) :
    core_rs.psbt.read_maps_loop iter reader ⦃ r after =>
      Skips (Many SmallMap (iter.end.val - iter.start.val)) (·.flatMap Map.bytes)
        reader r after ⦄ := by
  unfold core_rs.psbt.read_maps_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · obtain ⟨ n, hn ⟩ : ∃ n, iter.end.val - iter.start.val = n + 1 := ⟨ _, (by omega :
      _ = (iter.end.val - iter.start.val - 1) + 1) ⟩
    have hn' : iter'.end.val - iter'.start.val = n := by rw [he, hs]; omega
    simp only
    rw [hn]
    step as ⟨ r, r1, h1 ⟩
    rcases r with u | e
    · question_mark
      obtain ⟨ m, g1, h1 ⟩ := h1
      step as ⟨ r, r2, h2 ⟩
      rw [hn'] at h2
      rcases r with u | e
      · obtain ⟨ l, ⟨ hl, gl ⟩, h2 ⟩ := h2
        refine ⟨ m :: l, ⟨ by simp [hl], by simpa using ⟨ g1, gl ⟩ ⟩, ?_ ⟩
        simp only [h1, h2, List.flatMap_cons, List.append_assoc]
      · exact fail_later unique_small g1 h1 h2
    · question_mark
      exact fail_first h1
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ [], ⟨ by simp; omega, by simp ⟩, by simp ⟩
termination_by iter.end.val - iter.start.val
decreasing_by simp_all

@[step]
theorem read_maps_spec (reader : wire.Reader) (count : Usize) :
    core_rs.psbt.read_maps reader count ⦃ r after =>
      Skips (Many SmallMap count.val) (·.flatMap Map.bytes) reader r after ⦄ := by
  have h := read_maps_loop_spec { start := 0#usize, «end» := count } reader
  simpa [core_rs.psbt.read_maps] using h

@[step]
theorem skip_map_list_loop_spec (iter : core.ops.range.Range Usize) (reader : wire.Reader) :
    core_rs.psbt.skip_map_list_loop iter reader ⦃ r after =>
      Skips (Many (Short 0) (iter.end.val - iter.start.val)) (·.flatMap Map.bytes)
        reader r after ⦄ := by
  unfold core_rs.psbt.skip_map_list_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · obtain ⟨ n, hn ⟩ : ∃ n, iter.end.val - iter.start.val = n + 1 := ⟨ _, (by omega :
      _ = (iter.end.val - iter.start.val - 1) + 1) ⟩
    have hn' : iter'.end.val - iter'.start.val = n := by rw [he, hs]; omega
    simp only
    rw [hn]
    step as ⟨ r, r1, h1 ⟩
    rcases r with u | e
    · question_mark
      obtain ⟨ m, g1, h1 ⟩ := h1
      step as ⟨ r, r2, h2 ⟩
      rw [hn'] at h2
      rcases r with u | e
      · obtain ⟨ l, ⟨ hl, gl ⟩, h2 ⟩ := h2
        refine ⟨ m :: l, ⟨ by simp [hl], by simpa using ⟨ g1, gl ⟩ ⟩, ?_ ⟩
        simp only [h1, h2, List.flatMap_cons, List.append_assoc]
      · exact fail_later unique_short g1 h1 h2
    · question_mark
      exact fail_first h1
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ [], ⟨ by simp; omega, by simp ⟩, by simp ⟩
termination_by iter.end.val - iter.start.val
decreasing_by simp_all

@[step]
theorem skip_map_list_spec (reader : wire.Reader) (count : Usize) :
    core_rs.psbt.skip_map_list reader count ⦃ r after =>
      Skips (Many (Short 0) count.val) (·.flatMap Map.bytes) reader r after ⦄ := by
  have h := skip_map_list_loop_spec { start := 0#usize, «end» := count } reader
  simpa [core_rs.psbt.skip_map_list] using h

/-! ## Looking up a field -/

theorem refuse_key_data_loop_spec (kind : U64) (m : Map) (tail : List UInt8) (reader : wire.Reader)
    (f : Fields m) (h : left reader = Map.bytes m ++ tail) :
    core_rs.psbt.refuse_key_data_loop kind reader ⦃ r =>
      match r with
      | .Ok _ => ∀ p ∈ m, p.type = kind.val → p.data = []
      | .Err _ => ∃ p ∈ m, p.type = kind.val ∧ p.data ≠ [] ⦄ := by
  unfold core_rs.psbt.refuse_key_data_loop
  step with next_pair_spec reader m tail f h as ⟨ r, r1, h1 ⟩
  rcases h1 with ⟨ rfl, rfl, - ⟩ | ⟨ p, m', rfl, rfl, k, f', h1 ⟩
  · question_mark; simp
  question_mark
  have rest : ((pair p).type = kind.val → (pair p).data = []) →
      core_rs.psbt.refuse_key_data_loop kind r1 ⦃ r =>
      match r with
      | .Ok _ => ∀ q ∈ pair p :: m', q.type = kind.val → q.data = []
      | .Err _ => ∃ q ∈ pair p :: m', q.type = kind.val ∧ q.data ≠ [] ⦄ := by
    intro here
    apply WP.spec_mono (refuse_key_data_loop_spec kind m' tail r1 f' h1)
    rintro (_ | _) h2
    · simpa using ⟨ here, h2 ⟩
    · obtain ⟨ q, hq, h2 ⟩ := h2
      exact ⟨ q, by simp [hq], h2 ⟩
  have data_is : (pair p).data = [] ↔ p.data.val = [] := by simp [pair, Meaning.bytes]
  split
  · rename_i same
    step as ⟨ empty, h_empty ⟩
    split
    · exact rest fun _ => data_is.mpr (by simp_all)
    · simp only [WP.spec_ok]
      exact ⟨ pair p, by simp, by simp [pair, same], fun h => by simp_all ⟩
  · rename_i other
    exact rest fun h => absurd (UScalar.eq_of_val_eq h) other
termination_by m.length

theorem find_loop_spec (kind : U64) (m : Map) (tail : List UInt8) (reader : wire.Reader)
    (f : Fields m) (h : left reader = Map.bytes m ++ tail) :
    core_rs.psbt.find_loop kind reader ⦃ r => ∃ found, r = .Ok found ∧
      found.map (fun s => Meaning.bytes s.val) = (m.fields kind.val).head?.map Pair.value ⦄ := by
  unfold core_rs.psbt.find_loop
  step with next_pair_spec reader m tail f h as ⟨ r, r1, h1 ⟩
  rcases h1 with ⟨ rfl, rfl, - ⟩ | ⟨ p, m', rfl, rfl, k, f', h1 ⟩
  · question_mark; exact ⟨ none, rfl, rfl ⟩
  question_mark
  split
  · rename_i same
    simp only [WP.spec_ok]
    exact ⟨ _, rfl, by simp [Map.fields, pair, same] ⟩
  · rename_i other
    have : (pair p).type ≠ kind.val := fun h => other (UScalar.eq_of_val_eq h)
    apply WP.spec_mono (find_loop_spec kind m' tail r1 f' h1)
    rintro r ⟨ found, rfl, h2 ⟩
    exact ⟨ found, rfl, by simpa [Map.fields, this] using h2 ⟩
termination_by m.length

/-- A type without key data occurs at most once, because its key is always the same. -/
theorem has_first {m : Map} (f : Map.Fits m) {type : Nat}
    (plain : ∀ p ∈ m, p.type = type → p.data = []) :
    m.Has type ((m.fields type).head?.map Pair.value) := by
  have keys : ((m.fields type).map Pair.key).Nodup :=
    f.2.sublist ((List.filter_sublist).map _)
  have all : ∀ p ∈ m.fields type, p.type = type ∧ p.data = [] := by
    intro p hp
    obtain ⟨ hp, ht ⟩ := List.mem_filter.mp hp
    have ht := beq_iff_eq.mp ht
    exact ⟨ ht, plain p hp ht ⟩
  rcases e : m.fields type with _ | ⟨ p, _ | ⟨ q, l ⟩ ⟩
  · exact e
  · obtain ⟨ h1, h2 ⟩ := all p (by simp [e])
    show m.fields type = _
    rw [e]; cases p; simp_all
  · obtain ⟨ h1, h2 ⟩ := all p (by simp [e])
    obtain ⟨ h3, h4 ⟩ := all q (by simp [e])
    simp [e, Pair.key, h1, h2, h3, h4] at keys

theorem has_plain {m : Map} {type : Nat} {value : Option (List UInt8)} (h : m.Has type value) :
    ∀ p ∈ m, p.type = type → p.data = [] := by
  intro p hp ht
  have : p ∈ m.fields type := List.mem_filter.mpr ⟨ hp, by simp [ht] ⟩
  rcases value with _ | v <;> rw [h] at this <;> simp_all

theorem has_unique {m : Map} {type : Nat} {v w : Option (List UInt8)} (h : m.Has type v)
    (h' : m.Has type w) : v = w := by
  rcases v with _ | v <;> rcases w with _ | w <;> simp_all [Map.Has]

/-- The value of a field, if the map has it, and a refusal if its key holds data. -/
@[step]
theorem find_spec (map : Slice U8) (kind : U64) (m : Map) (tail : List UInt8) (f : m.Fits)
    (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.psbt.find map kind ⦃ r =>
      match r with
      | .Ok found => m.Has kind.val (found.map fun s => Meaning.bytes s.val)
      | .Err _ => ∀ value, ¬ m.Has kind.val value ⦄ := by
  unfold core_rs.psbt.find core_rs.psbt.refuse_key_data
  step as ⟨ r0, h0 ⟩
  step with refuse_key_data_loop_spec kind m tail r0 f.1 (h0.trans h) as ⟨ r, h1 ⟩
  rcases r with u | e
  · question_mark
    step as ⟨ r0, h0 ⟩
    apply WP.spec_mono (find_loop_spec kind m tail r0 f.1 (h0.trans h))
    rintro r ⟨ found, rfl, h2 ⟩
    show m.Has _ _
    rw [h2]
    exact has_first f h1
  · question_mark
    obtain ⟨ p, hp, ht, hd ⟩ := h1
    exact fun value has => hd (has_plain has p hp ht)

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
    have hv := v.version
    rw [← (known p t v e).1] at hv
    obtain ⟨ v, h, - ⟩ := version_of hv
    exact h3 v h
  question_mark
  step as ⟨ r, h4 ⟩
  rcases r with u | e
  swap
  · question_mark
    intro p t v _ e
    have hv := v.version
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
    have h := v.transaction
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
    exact vg (by simpa using v.globalTypes)
  question_mark
  step with check_v0_spec inputs tx.input_count 14#u64 18#u64 is [] (gi.1.trans st.input_count.symm)
    (fun m hm => (gi.2 m hm).1.1) (by simpa using h_inputs) as ⟨ r, vi ⟩
  rcases r with u | e
  swap
  · question_mark
    intro p t v _ e
    have := v.inputTypes
    rw [same p t v e] at this
    exact vi this
  question_mark
  step with check_v0_spec outputs tx.output_count 3#u64 4#u64 os [] (go.1.trans st.output_count.symm)
    (fun m hm => (go.2 m hm).1.1) (by rw [h_outputs, h8, h9]) as ⟨ r, vo ⟩
  rcases r with u | e
  swap
  · question_mark
    intro p t v _ e
    have := v.outputTypes
    rw [same p t v e] at this
    exact vo this
  question_mark
  refine ⟨ ⟨ g, is, os ⟩, t0, ⟨ h_head, st, h_inputs, ?_, ?_,
    ⟨ sg, fun m hm => (gi.2 m hm).2, fun m hm => (go.2 m hm).2 ⟩ ⟩, ?_ ⟩
  · rw [h_outputs, h8, h9, List.append_nil]
  · exact ⟨ fg, fun m hm => (gi.2 m hm).1, fun m hm => (go.2 m hm).1, version_or _ h3 h4, by rw [h6]; exact h5, st.fits, st.unsigned, gi.1,
      go.1, vg g (by simp), vi, vo ⟩
  · rw [h1, h2, h7, h8, h9]
    simp only [Psbt.bytes, List.append_assoc, List.append_nil]

/-! ## The map of one input or output -/

theorem skip_maps_spec (maps : Slice U8) (count : Usize) (l : List Map) (f : ∀ m ∈ l, SmallMap m)
    (h : Meaning.bytes maps.val = l.flatMap Map.bytes) (lt : count.val < l.length) :
    core_rs.psbt.skip_maps maps count ⦃ r => ∃ rest tail, r = .Ok rest ∧ (l[count.val]).Fits ∧
      Meaning.bytes rest.val = (l[count.val]).bytes ++ tail ⦄ := by
  unfold core_rs.psbt.skip_maps
  obtain ⟨ before, behind, e, gb, -, known ⟩ := known_at unique_short (fun m hm => short (f m hm)) lt
  step as ⟨ r0, h0 ⟩
  rw [h] at h0
  step as ⟨ r, r1, h1 ⟩
  rcases r with done | err
  swap
  · exact absurd (h0.trans e) (h1 _ _ gb)
  question_mark
  obtain ⟨ l', gl, h1 ⟩ := h1
  step as ⟨ rest, h2 ⟩
  exact ⟨ rest, behind, rfl, (f _ (List.getElem_mem _)).1, h2.trans (known l' _ gl (h0.symm.trans h1)) ⟩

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

/-- The bytes of a file determine it, and the transaction that it is for. -/
theorem psbt_unique {bytes : List UInt8} {p p' : Psbt} {t t' : Spec.Transaction}
    (h : EncodesPsbt bytes p t) (h' : EncodesPsbt bytes p' t') : p = p' ∧ t = t' := by
  obtain ⟨ v, e ⟩ := h
  obtain ⟨ v', e' ⟩ := h'
  have e := e.trans e'.symm
  simp only [Psbt.bytes, List.append_assoc] at e
  obtain ⟨ hg, e1 ⟩ := unique_map _ _ _ _ v.global v'.global (List.append_cancel_left e)
  have ht : t = t' := by
    have h := v.transaction
    rw [hg] at h
    have := has_unique h v'.transaction
    exact encodes_unique ⟨ v.fits, by simpa using this ⟩ ⟨ v'.fits, rfl ⟩
  subst ht
  obtain ⟨ hi, e2 ⟩ := unique_many unique_map _ _ _ _ _ ⟨ v.inputMaps, v.inputs ⟩
    ⟨ v'.inputMaps, v'.inputs ⟩ e1
  have ho := (unique_many unique_map _ _ _ [] [] ⟨ v.outputMaps, v.outputs ⟩
    ⟨ v'.outputMaps, v'.outputs ⟩ (by simpa using e2)).1
  obtain ⟨ g, i, o ⟩ := p
  obtain ⟨ g', i', o' ⟩ := p'
  simp_all

end Proofs
