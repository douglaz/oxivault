import OxivaultSigner.Proofs.Maps
import OxivaultSigner.Proofs.Laws
import OxivaultSigner.Spec.V2

/-! # Reading one transaction field of a version 2 file -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader)
open Spec

namespace Proofs.V2

theorem field_has {m : Map} {k : Nat} {v : Option (List UInt8)} :
    Spec.V2.field m k = some v ↔ m.Has k v := by
  unfold Spec.V2.field
  have all : ∀ f ∈ m.fields k, f.type = k := by
    intro f hf
    exact beq_iff_eq.mp (List.mem_filter.mp hf).2
  cases e : m.fields k with
  | nil => cases v <;> simp [Map.Has, e]
  | cons a rest =>
    have ha := all a (by simp [e])
    obtain ⟨ty, data, value⟩ := a
    change ty = k at ha
    subst ty
    cases rest <;> cases data <;> cases v <;> simp [Map.Has, e]

theorem lookup (s : Slice U8) (k : U64) (m : Map) (tail : List UInt8)
    (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.psbt.find s k ⦃ r =>
      Spec.V2.field m k.val = match r with
        | .Ok v => some (v.map fun b => Meaning.bytes b.val)
        | .Err _ => none ⦄ := by
  apply WP.spec_mono (find_spec s k m tail f e)
  rintro (v|err) h
  · exact field_has.mpr h
  · cases eq : Spec.V2.field m k.val with
    | none => rfl
    | some v => exact absurd (field_has.mp eq) (h v)

theorem required (s : Slice U8) (k : U64) (m : Map) (tail : List UInt8)
    (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.fields_v2.required s k ⦃ r =>
      Spec.V2.required m k.val = match r with
        | .Ok v => some (Meaning.bytes v.val)
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.required Spec.V2.required
  step with lookup s k m tail f e as ⟨r, hr⟩
  rw [hr]
  rcases r with (_ | v) | err <;> question_mark <;> rfl

theorem fits (bs : List UInt8) : ofLittleEndian bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have := b.toNat_lt
    rw [List.length_cons, pow_succ, ofLittleEndian]
    omega

theorem exact_number (n : Nat) (bs : List UInt8) (value : Nat) :
    Spec.V2.number n bs = some value ↔ value < 256 ^ n ∧ bs = littleEndian n value := by
  simp only [Spec.V2.number]
  constructor
  · split
    · rename_i len
      rintro h
      obtain rfl := Option.some.inj h
      rw [← len]
      exact ⟨fits bs, (Proofs.Derive.littleEndian_of bs).symm⟩
    · simp
  · rintro ⟨f, rfl⟩
    simp [Proofs.Laws.of_littleEndian n value f]



theorem number (s : Slice U8) :
    core_rs.fields_v2.number s ⦃ r =>
      Spec.V2.number 4 (Meaning.bytes s.val) = match r with
        | .Ok v => some v.val
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.number
  step as ⟨r0, h0⟩
  rw [← h0]
  step as ⟨r, r1, h1⟩
  rcases r with n | err
  · question_mark
    obtain ⟨fit, eq⟩ := h1
    step as ⟨r, h2⟩
    rcases r with u | err
    · question_mark
      exact (exact_number _ _ _).mpr ⟨fit, by rw [eq, h2, List.append_nil]⟩
    · question_mark
      have ne : (left r0).length ≠ 4 := by
        rw [eq, List.length_append, littleEndian_length]
        have := List.length_pos_iff.mpr h2
        omega
      simp [Spec.V2.number, ne]
  · question_mark
    have ne : (left r0).length ≠ 4 := by
      intro len
      have b := fits (left r0)
      have eq := Proofs.Derive.littleEndian_of (left r0)
      rw [len] at b eq
      exact h1 _ [] b (by rw [eq, List.append_nil])
    simp [Spec.V2.number, ne]

theorem amount (s : Slice U8) :
    core_rs.fields_v2.amount s ⦃ r =>
      Spec.V2.number 8 (Meaning.bytes s.val) = match r with
        | .Ok v => some v.val
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.amount
  step as ⟨r0, h0⟩
  rw [← h0]
  step as ⟨r, r1, h1⟩
  rcases r with n | err
  · question_mark
    obtain ⟨fit, eq⟩ := h1
    step as ⟨r, h2⟩
    rcases r with u | err
    · question_mark
      exact (exact_number _ _ _).mpr ⟨fit, by rw [eq, h2, List.append_nil]⟩
    · question_mark
      have ne : (left r0).length ≠ 8 := by
        rw [eq, List.length_append, littleEndian_length]
        have := List.length_pos_iff.mpr h2
        omega
      simp [Spec.V2.number, ne]
  · question_mark
    have ne : (left r0).length ≠ 8 := by
      intro len
      have b := fits (left r0)
      have eq := Proofs.Derive.littleEndian_of (left r0)
      rw [len] at b eq
      exact h1 _ [] b (by rw [eq, List.append_nil])
    simp [Spec.V2.number, ne]

theorem optional (s : Slice U8) (k : U64) (fallback : U32) (m : Map) (tail : List UInt8)
    (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.fields_v2.optional s k fallback ⦃ r =>
      Spec.V2.optional m k.val fallback.val = match r with
        | .Ok v => some v.val
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.optional Spec.V2.optional
  step with lookup s k m tail f e as ⟨r, hr⟩
  rw [hr]
  rcases r with (_ | v) | err
  · question_mark; rfl
  · question_mark
    exact number v
  · question_mark; rfl

theorem input (s : Slice U8) (m : Map) (tail : List UInt8)
    (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.fields_v2.input s ⦃ r =>
      Spec.V2.input m = match r with
        | .Ok v => some (Meaning.input v)
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.input Spec.V2.input
  step with required s 14#u64 m tail f e as ⟨r, hr⟩
  change Spec.V2.required m 14 = _ at hr
  rw [hr]
  rcases r with txid | err
  swap
  · question_mark; rfl
  question_mark
  step as ⟨r0, h0⟩
  step as ⟨r, r1, h1⟩
  rw [← h0]
  rcases r with id | err
  swap
  · question_mark
    have bad : (left r0).length ≠ 32 := fun len => h1 _ [] len (List.append_nil _).symm
    simp [bad, guard]
  question_mark
  obtain ⟨size, eq⟩ := h1
  simp only [_root_.id] at eq
  step as ⟨r, h2⟩
  rcases r with u | err
  swap
  · question_mark
    have bad : (left r0).length ≠ 32 := by
      rw [eq, List.length_append, size]
      have := List.length_pos_iff.mpr h2
      omega
    simp [bad, guard]
  question_mark
  rw [eq, h2, List.append_nil]
  simp only [Option.bind_eq_bind, Option.bind_some, size, guard, ↓reduceIte]
  step with required s 15#u64 m tail f e as ⟨r, h3⟩
  change Spec.V2.required m 15 = _ at h3
  rw [h3]
  rcases r with bytes | err
  swap
  · question_mark; rfl
  question_mark
  step with number bytes as ⟨r, h4⟩
  simp only [Option.bind_eq_bind, Option.bind_some, h4]
  rcases r with index | err
  swap
  · question_mark; rfl
  question_mark
  step with optional s 16#u64 4294967295#u32 m tail f e as ⟨r, h5⟩
  change Spec.V2.optional m 16 4294967295 = _ at h5
  rw [h5]
  rcases r with seq | err <;> question_mark <;> rfl

theorem output (s : Slice U8) (m : Map) (tail : List UInt8)
    (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.fields_v2.output s ⦃ r =>
      Spec.V2.output m = match r with
        | .Ok v => some (Meaning.output v)
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.output Spec.V2.output
  step with required s 3#u64 m tail f e as ⟨r, h1⟩
  change Spec.V2.required m 3 = _ at h1
  rw [h1]
  rcases r with bytes | err
  swap
  · question_mark; rfl
  question_mark
  step with amount bytes as ⟨r, h2⟩
  simp only [Option.bind_eq_bind, Option.bind_some, h2]
  rcases r with value | err
  swap
  · question_mark; rfl
  question_mark
  step with required s 4#u64 m tail f e as ⟨r, h3⟩
  change Spec.V2.required m 4 = _ at h3
  rw [h3]
  rcases r with script | err <;> question_mark <;> rfl

theorem limit (s : Slice U8) (k : U64) (lo hi : U32) (m : Map) (tail : List UInt8)
    (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.fields_v2.limit s k lo hi ⦃ r =>
      Spec.V2.limit m k.val lo.val hi.val = match r with
        | .Ok v => some v.val
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.limit Spec.V2.limit
  step with lookup s k m tail f e as ⟨r, hr⟩
  rw [hr]
  rcases r with (_ | v) | err
  · question_mark; rfl
  · question_mark
    step with number v as ⟨r, h⟩
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, h]
    rcases r with n | err
    · question_mark
      split_ifs
      · have bad : ¬ (lo.val ≤ n.val ∧ n.val ≤ hi.val) := by scalar_tac
        simp [guard, bad]
      · have bad : ¬ (lo.val ≤ n.val ∧ n.val ≤ hi.val) := by scalar_tac
        simp [guard, bad]
      · have good : lo.val ≤ n.val ∧ n.val ≤ hi.val := by scalar_tac
        simp [guard, good]
    · question_mark; rfl
  · question_mark; rfl

def locks (s : core_rs.fields_v2.Locks) : Spec.V2.Locks :=
  ⟨s.height.val, s.time.val, s.height_only, s.time_only⟩

theorem add (state : core_rs.fields_v2.Locks) (s : Slice U8) (m : Map) (tail : List UInt8)
    (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.fields_v2.Locks.add state s ⦃ r after =>
      (locks state).includeInput m = match r with
        | .Ok _ => some (locks after)
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.Locks.add Spec.V2.Locks.includeInput
  step with limit s 18#u64 1#u32 499999999#u32 m tail f e as ⟨r, h⟩
  change Spec.V2.limit m 18 1 499999999 = _ at h
  rw [h]
  rcases r with height | err
  swap
  · question_mark; rfl
  question_mark
  step with limit s 17#u64 500000000#u32 4294967295#u32 m tail f e as ⟨r, h⟩
  change Spec.V2.limit m 17 500000000 4294967295 = _ at h
  rw [h]
  rcases r with time | err
  swap
  · question_mark; rfl
  question_mark
  have eq0 (x : U32) : (x = 0#u32) ↔ x.val = 0 :=
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  have ne0 (x : U32) : (x != 0#u32) = true ↔ x.val ≠ 0 := by rw [bne_iff_ne, ne_eq, eq0]
  have max_eq (x y : U32) : max x.val y.val = (if y > x then y else x).val := by
    split
    · exact max_eq_right (by scalar_tac)
    · exact max_eq_left (by scalar_tac)
  simp only [Option.bind_eq_bind, Option.bind_some, locks, max_eq, ne0, eq0]
  split_ifs <;> simp_all only [WP.spec_ok, WP.uncurry'_pair, Std.bind_ok, eq0,
    Bool.not_eq_true, Bool.false_or, Bool.true_or, Bool.false_and, Bool.true_and,
    bne_iff_ne, decide_eq_true_eq] <;> simp_all [eq0]
  all_goals apply Bool.eq_iff_iff.mpr; simp_all

theorem choose (state : core_rs.fields_v2.Locks) (fallback : U32) :
    core_rs.fields_v2.Locks.choose state fallback ⦃ r =>
      (locks state).choose fallback.val = match r with
        | .Ok value => some value.val
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.Locks.choose Spec.V2.Locks.choose locks
  split_ifs <;> simp [WP.spec_ok] <;> scalar_tac

theorem byte (s : Slice U8) :
    core_rs.fields_v2.byte s ⦃ r =>
      Spec.V2.number 1 (Meaning.bytes s.val) = match r with
        | .Ok v => some v.val
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.byte
  simp only
  split
  · have bad : s.val.length ≠ 1 := by scalar_tac
    simp [WP.spec_ok, Spec.V2.number, bytes_length, bad]
  · have len : s.val.length = 1 := by scalar_tac
    step as ⟨x, hx⟩
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp len
    apply (exact_number _ _ _).mpr
    have := (fromLE_toNat [y.bv]).1
    exact ⟨by scalar_tac, by simp_all [Meaning.bytes, Meaning.byte, BitVec.fromLEBytes, littleEndian]⟩

theorem count (s : Slice U8) (k : U64) (bound : Usize) (empty large : refusal.Refusal)
    (m : Map) (tail : List UInt8) (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.fields_v2.count s k bound empty large ⦃ r =>
      Spec.V2.count m k.val bound.val = match r with
        | .Ok v => some v.val
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.count Spec.V2.count
  step with required s k m tail f e as ⟨r, hr⟩
  rw [hr]
  rcases r with v | err
  swap
  · question_mark; rfl
  question_mark
  step with byte v as ⟨r, h⟩
  simp only [Option.bind_eq_bind, Option.bind_some, h]
  rcases r with n | err
  swap
  · question_mark; rfl
  question_mark
  step with UScalar.cast_inBounds_spec as ⟨c, hc⟩
  split_ifs
  · have bad : ¬ (0 < n.val ∧ n.val ≤ bound.val) := by scalar_tac
    simp [WP.spec_ok, guard, bad]
  · have bad : ¬ (0 < n.val ∧ n.val ≤ bound.val) := by scalar_tac
    simp [WP.spec_ok, guard, bad]
  · have good : 0 < n.val ∧ n.val ≤ bound.val := by scalar_tac
    simp [WP.spec_ok, guard, good, hc]

def headerValue (h : core_rs.fields_v2.Header) : Spec.V2.Header :=
  ⟨h.version.val, h.fallback.val, h.inputs.val, h.outputs.val⟩

theorem header (s : Slice U8) (m : Map) (tail : List UInt8)
    (f : m.Fits) (e : Meaning.bytes s.val = m.bytes ++ tail) :
    core_rs.fields_v2.header s ⦃ r =>
      Spec.V2.header m = match r with
        | .Ok v => some (headerValue v)
        | .Err _ => none ⦄ := by
  unfold core_rs.fields_v2.header Spec.V2.header
  step with lookup s 0#u64 m tail f e as ⟨r, h0⟩
  change Spec.V2.field m 0 = _ at h0
  rw [h0]
  rcases r with (_ | bad) | err
  case Ok.some => question_mark; simp [core.option.Option.is_none, WP.spec_ok, guard]
  case Err => question_mark; rfl
  question_mark
  simp only [core.option.Option.is_none, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
    Option.map_none, Option.isNone_none, guard]
  step with required s 2#u64 m tail f e as ⟨r, h1⟩
  change Spec.V2.required m 2 = _ at h1
  rw [h1]
  rcases r with value | err
  swap
  · question_mark; rfl
  question_mark
  step with number value as ⟨r, h2⟩
  simp only [Option.bind_eq_bind, Option.bind_some, h2]
  rcases r with v | err
  swap
  · question_mark; rfl
  question_mark
  step with optional s 3#u64 0#u32 m tail f e as ⟨r, h3⟩
  change Spec.V2.optional m 3 0 = _ at h3
  rw [h3]
  rcases r with fallback | err
  swap
  · question_mark; rfl
  question_mark
  step with count s 4#u64 _ _ _ m tail f e as ⟨r, h4⟩
  rw [max_inputs] at h4
  change Spec.V2.count m 4 maxInputs = _ at h4
  rw [h4]
  rcases r with ni | err
  swap
  · question_mark; rfl
  question_mark
  step with count s 5#u64 _ _ _ m tail f e as ⟨r, h5⟩
  rw [max_outputs] at h5
  change Spec.V2.count m 5 maxOutputs = _ at h5
  rw [h5]
  rcases r with no | err
  swap
  · question_mark; rfl
  question_mark
  step with lookup s 6#u64 m tail f e as ⟨r, h6⟩
  change Spec.V2.field m 6 = _ at h6
  rw [h6]
  rcases r with (_ | flags) | err
  · question_mark; rfl
  · question_mark
    step with byte flags as ⟨r, h7⟩
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, h7]
    rcases r with bits | err
    · question_mark
      step as ⟨low, low_eq⟩
      split
      · have bad : bits.val % 4 ≠ 0 := by scalar_tac
        simp [WP.spec_ok, guard, bad]
      · have good : bits.val % 4 = 0 := by scalar_tac
        simp [WP.spec_ok, guard, good, headerValue]
    · question_mark; rfl
  · question_mark; rfl

end Proofs.V2
