import OxivaultSigner.Generated.Address
import OxivaultSigner.Proofs.Loops
import OxivaultSigner.Proofs.Hash
import OxivaultSigner.Spec.Address
import Mathlib.Tactic.IntervalCases

/-! # Addresses -/

open Aeneas Aeneas.Std Result
open core_rs.address (Text Encoder)

namespace Proofs

open Spec

/-! ## The checksum of Bech32 -/

theorem generator_is : words core_rs.address.GENERATOR = bech32Generator := by
  simp only [core_rs.address.GENERATOR, words, Array.make]; rfl

def polymodRound (b chk : BitVec 32) (i : Nat) : BitVec 32 :=
  if b.getLsbD i then chk ^^^ bech32Generator[i]! else chk

theorem bit_is_set (x y : U32) (n : Nat) (h : word y = (word x >>> n) &&& 1#32) :
    y = 1#u32 ↔ (word x).getLsbD n = true := by
  have e : word y = BitVec.setWidth 32 (BitVec.ofBool ((word x).getLsbD n)) := by
    rw [h, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
    simp
  constructor
  · rintro rfl
    by_contra n
    rw [Bool.not_eq_true] at n
    rw [n] at e
    exact absurd e (by decide)
  · intro b
    rw [b] at e
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat e)

theorem step_loop_spec (iter : core.ops.range.Range Usize) (top check : U32)
    (e : iter.end.val = 5) :
    core_rs.address.step_loop iter top check ⦃ r =>
      word r = ((List.range 5).drop iter.start.val).foldl (polymodRound (word top)) (word check) ⦄ := by
  unfold core_rs.address.step_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    have lt : iter.start.val < 5 := by omega
    rw [List.drop_eq_getElem_cons (by simpa using lt), List.foldl_cons, List.getElem_range]
    step as ⟨ i1, h1, h1' ⟩
    step as ⟨ i2, h2, h2' ⟩
    have w1 : word i1 = word top >>> iter.start.val := h1'
    have w2 : word i2 = word i1 &&& 1#32 := h2'
    have set := bit_is_set top i2 iter.start.val (by rw [w2, w1])
    split
    · rename_i yes
      step as ⟨ g, hg ⟩
      step as ⟨ check1, h3, h3' ⟩
      have hg' : word g = bech32Generator[iter.start.val]! := by
        rw [hg, ← generator_is, words_getElem! _ _ (by simpa using lt)]
      apply WP.spec_mono (step_loop_spec iter' top check1 (by rw [he, e]))
      intro r hr
      have w3 : word check1 = word check ^^^ word g := h3'
      rw [hr, hs, polymodRound, ite_eq_left (set.mp yes), ← hg', w3]
    · rename_i no
      apply WP.spec_mono (step_loop_spec iter' top check (by rw [he, e]))
      intro r hr
      rw [hr, hs, polymodRound, ite_eq_right (fun h => no (set.mpr h))]
  · simp only [WP.spec_ok]
    rw [List.drop_of_length_le (by simp; omega)]; rfl
termination_by iter.end.val - iter.start.val
decreasing_by all_goals (rw [he, hs]; omega)

@[step]
theorem step_spec (check : U32) (value : U8) :
    core_rs.address.step check value ⦃ r => word r = polymodStep (word check) value.val ⦄ := by
  unfold core_rs.address.step
  step as ⟨ top, h1, h1' ⟩
  step as ⟨ i, h2, h2' ⟩
  step as ⟨ i1, h3, h3' ⟩
  step as ⟨ i2, h4 ⟩
  step as ⟨ check1, h5, h5' ⟩
  apply WP.spec_mono (step_loop_spec { start := 0#usize, «end» := 5#usize } top check1 rfl)
  intro r hr
  have t : word top = word check >>> 25 := h1'
  have c : word check1 = ((word check &&& 0x1ffffff) <<< 5) ^^^ BitVec.ofNat 32 value.val := by
    have w1 : word i = word check &&& 0x1ffffff := h2'
    have w2 : word i1 = word i <<< 5 := h3'
    have w3 : word check1 = word i1 ^^^ word i2 := h5'
    have w4 : word i2 = BitVec.ofNat 32 value.val := by
      apply BitVec.eq_of_toNat_eq
      rw [h4]
      show (UScalar.cast UScalarTy.U32 value).val = _
      have := value.hBounds
      simp only [BitVec.toNat_ofNat]
      scalar_tac
    rw [w3, w2, w1, w4]
  rw [hr, t, c]
  rfl

/-! ## A text that grows -/

def Holds (t : Text) (s : List UInt8) : Prop :=
  t.length.val = s.length ∧ s.length ≤ 90 ∧ Meaning.bytes (t.bytes.val.take t.length.val) = s

@[step]
theorem text_new_spec : core_rs.address.Text.new ⦃ t => Holds t [] ∧ t.length.val = 0 ⦄ := by
  simp [core_rs.address.Text.new, Holds, Meaning.bytes]

@[step]
theorem text_push_spec (t : Text) (byte : U8) (s : List UInt8) (h : Holds t s)
    (room : s.length < 90) :
    core_rs.address.Text.push t byte ⦃ t' => Holds t' (s ++ [Meaning.byte byte]) ⦄ := by
  unfold core_rs.address.Text.push
  obtain ⟨ h1, h2, h3 ⟩ := h
  step as ⟨ a, ha ⟩
  step as ⟨ n, hn ⟩
  refine ⟨ by simp [hn, h1], by simp; omega, ?_ ⟩
  simp only [ha, hn, Array.set_val_eq]
  rw [take_set_succ _ _ _ (by simp; omega)]
  simp only [Meaning.bytes, List.map_append, List.map_cons, List.map_nil] at *
  rw [h3]

@[step]
theorem as_bytes_spec (t : Text) (s : List UInt8) (h : Holds t s) :
    core_rs.address.Text.as_bytes t ⦃ b => Meaning.bytes b.val = s ⦄ := by
  unfold core_rs.address.Text.as_bytes
  obtain ⟨ h1, h2, h3 ⟩ := h
  rw [Array.index_SliceIndexRangeToUsizeSlice]
  step as ⟨ b, hb, _ ⟩
  rw [hb, ← h3]
  simp [List.slice, Array.to_slice]

/-! ## Groups of five bits -/

/-- The bit at position `k` of a program, and zero behind its end. -/
def bitAt (program : List UInt8) (k : Nat) : Nat :=
  (program.getD (k / 8) 0).toNat / 2 ^ (7 - k % 8) % 2

theorem bits_length (b : UInt8) : (bits b).length = 8 := by simp [bits]

theorem all_bits_length (program : List UInt8) :
    (program.flatMap bits).length = 8 * program.length := by
  induction program with
  | nil => rfl
  | cons b p ih => simp [ih, bits_length]; omega

theorem all_bits_get (program : List UInt8) (k : Nat) :
    (program.flatMap bits).getD k 0 = bitAt program k := by
  induction program generalizing k with
  | nil => simp [bitAt]
  | cons b p ih =>
    rw [List.flatMap_cons]
    by_cases h : k < 8
    · rw [List.getD_append _ _ _ _ (by simpa [bits_length] using h)]
      have h0 : k / 8 = 0 := by omega
      have h1 : k % 8 = k := by omega
      simp only [bitAt, h0, h1, List.getD_cons_zero, bits]
      rw [List.getD_eq_getElem _ _ (by simpa using h)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp [bits_length]; omega), bits_length, ih]
      have h0 : k / 8 = (k - 8) / 8 + 1 := by omega
      have h1 : k % 8 = (k - 8) % 8 := by omega
      simp only [bitAt, h0, h1, List.getD_cons_succ]

def padded (program : List UInt8) : List Nat :=
  program.flatMap bits ++ List.replicate ((5 - (program.flatMap bits).length % 5) % 5) 0

theorem padded_length (program : List UInt8) :
    (padded program).length = 5 * ((program.length * 8 + 4) / 5) := by
  simp only [padded, List.length_append, all_bits_length, List.length_replicate]
  omega

theorem padded_get (program : List UInt8) (k : Nat) :
    (padded program).getD k 0 = bitAt program k := by
  rw [← all_bits_get]
  by_cases h : k < (program.flatMap bits).length
  · rw [padded, List.getD_append _ _ _ _ h]
  · rw [padded, List.getD_append_right _ _ _ _ (by omega),
      List.getD_eq_default (l := program.flatMap bits) _ (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

theorem groups_length (program : List UInt8) :
    (fiveBitGroups program).length = (program.length * 8 + 4) / 5 := by
  show ((pieces 5 (padded program)).map _).length = _
  simp [pieces, padded_length]

theorem take_five (l : List Nat) (n : Nat) (h : n + 5 ≤ l.length) :
    (l.drop n).take 5 =
      [l.getD n 0, l.getD (n + 1) 0, l.getD (n + 2) 0, l.getD (n + 3) 0, l.getD (n + 4) 0] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    have : n + i < l.length := by omega
    interval_cases i <;> simp [List.getD_eq_getElem?_getD, this, show n < l.length by omega]

theorem groups_get (program : List UInt8) (i : Nat) (h : i < (program.length * 8 + 4) / 5) :
    ((fiveBitGroups program)[i]! : Nat) = 16 * bitAt program (5 * i) + 8 * bitAt program (5 * i + 1) +
      4 * bitAt program (5 * i + 2) + 2 * bitAt program (5 * i + 3) + bitAt program (5 * i + 4) := by
  have h' : i < (fiveBitGroups program).length := by rw [groups_length]; exact h
  rw [getElem!_pos (fiveBitGroups program) i h']
  have : (fiveBitGroups program)[i] =
      (((padded program).drop (5 * i)).take 5).foldl (fun value bit => 2 * value + bit) 0 := by
    simp only [fiveBitGroups, pieces, List.getElem_map, List.getElem_range]; rfl
  rw [this, take_five _ _ (by rw [padded_length]; omega)]
  simp only [padded_get, List.foldl_cons, List.foldl_nil]
  omega

/-- Five bits out of two bytes. -/
theorem window (program : List UInt8) (i q r a b : Nat) (split : 5 * i = 8 * q + r) (hr : r < 8)
    (ha : (program.getD q 0).toNat = a) (hb : (program.getD (q + 1) 0).toNat = b)
    (small : b < 256) :
    (a * 256 + b) / 2 ^ (11 - r) % 32 =
      16 * bitAt program (5 * i) + 8 * bitAt program (5 * i + 1) +
      4 * bitAt program (5 * i + 2) + 2 * bitAt program (5 * i + 3) + bitAt program (5 * i + 4) := by
  have here (j : Nat) (h : r + j < 8) : bitAt program (5 * i + j) = a / 2 ^ (7 - (r + j)) % 2 := by
    rw [bitAt, show (5 * i + j) / 8 = q by omega, show (5 * i + j) % 8 = r + j by omega, ha]
  have next (j : Nat) (h : 8 ≤ r + j) (h' : j < 8) :
      bitAt program (5 * i + j) = b / 2 ^ (15 - (r + j)) % 2 := by
    rw [bitAt, show (5 * i + j) / 8 = q + 1 by omega, show (5 * i + j) % 8 = r + j - 8 by omega,
      hb, show 7 - (r + j - 8) = 15 - (r + j) by omega]
  rw [show bitAt program (5 * i) = bitAt program (5 * i + 0) by rfl]
  interval_cases r <;>
    simp only [here, next, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, Nat.reduceLT,
      Nat.reduceLeDiff] <;> omega

theorem byte_toNat (b : U8) : (Meaning.byte b).toNat = b.val := rfl

theorem bytes_getD (s : List U8) (i : Nat) (h : i < s.length) :
    ((Meaning.bytes s).getD i 0).toNat = s[i]!.val := by
  rw [List.getD_eq_getElem _ _ (by simpa [bytes_length] using h), getElem!_pos s i h]
  simp [Meaning.bytes, byte_toNat]

@[step]
theorem five_bits_spec (program : Slice U8) (i : Usize)
    (h : i.val < (program.val.length * 8 + 4) / 5) (small : program.val.length ≤ 4000) :
    core_rs.address.five_bits program i ⦃ r =>
      r.val = (fiveBitGroups (Meaning.bytes program.val))[i.val]! ∧ r.val < 32 ⦄ := by
  unfold core_rs.address.five_bits
  have hb := groups_get (Meaning.bytes program.val) i.val (by rw [bytes_length]; exact h)
  step as ⟨ bit, h1 ⟩
  step as ⟨ q, h2 ⟩
  step as ⟨ a, h3 ⟩
  step as ⟨ first, h4 ⟩
  step as ⟨ q1, h5 ⟩
  have low : (Meaning.bytes program.val).getD q.val 0 = Meaning.byte a := by
    rw [List.getD_eq_getElem _ _ (by rw [bytes_length]; scalar_tac)]
    simp [Meaning.bytes, h3]
  have small_a : first.val = a.val := by scalar_tac
  -- The second byte, or zero behind the end.
  have second : (if q1 < program.len then (do
        let i5 ← q + 1#usize
        let i6 ← program.index_usize i5
        ok (UScalar.cast UScalarTy.U32 i6)) else ok 0#u32) ⦃ b => b.val < 256 ∧
      ((Meaning.bytes program.val).getD (q.val + 1) 0).toNat = b.val ⦄ := by
    split
    · step as ⟨ q2, h6 ⟩
      step as ⟨ b, h7 ⟩
      have : (UScalar.cast UScalarTy.U32 b).val = b.val := by scalar_tac
      refine ⟨ by scalar_tac, ?_ ⟩
      rw [List.getD_eq_getElem _ _ (by rw [bytes_length]; scalar_tac), this]
      simp [Meaning.bytes, h7, h6, byte_toNat]
    · simp only [WP.spec_ok]
      refine ⟨ by decide, ?_ ⟩
      rw [List.getD_eq_default _ _ (by rw [bytes_length]; scalar_tac)]; rfl
  step with second as ⟨ b, small_b, high ⟩
  step as ⟨ i5, h6 ⟩
  step as ⟨ i6, h7 ⟩
  step as ⟨ r, h8 ⟩
  step as ⟨ i8, h9 ⟩
  step as ⟨ i9, h10, h10' ⟩
  step as ⟨ i10, h11, h11' ⟩
  have five : i10.val = i9.val % 32 := by
    rw [h11]
    show i9.val &&& 31 = _
    exact Nat.and_two_pow_sub_one_eq_mod i9.val 5
  have cast : (UScalar.cast UScalarTy.U8 i10).val = i10.val := by scalar_tac
  have hw := window (Meaning.bytes program.val) i.val q.val r.val a.val b.val (by omega) (by omega)
    (by rw [low, byte_toNat]) high small_b
  rw [cast, five, hb, ← hw, h10, h9, h7, h6, small_a, Nat.shiftRight_eq_div_pow]
  exact ⟨ rfl, Nat.mod_lt _ (by decide) ⟩

/-! ## Bech32 -/

/-- The character for a value. -/
def char32 (v : Nat) : UInt8 := bech32Charset[v]!

theorem charset_is : Meaning.bytes core_rs.address.BECH32.val = bech32Charset := by
  simp only [core_rs.address.BECH32, Array.make]; rfl

theorem char_is (i : Nat) (h : i < 32) (b : U8)
    (hb : b = core_rs.address.BECH32.val[i]'(by simpa using h)) : Meaning.byte b = char32 i := by
  have len : i < bech32Charset.length := by rw [← charset_is, bytes_length]; simpa using h
  rw [char32, getElem!_pos bech32Charset i len, hb]
  simp only [← charset_is, Meaning.bytes, List.getElem_map]

/-- The encoder has taken in these values. -/
def Taken (e : Encoder) (values : List Nat) : Prop :=
  word e.check = polymod (hrpExpand (ascii "tb") ++ values) ∧
  Holds e.text (ascii "tb1" ++ values.map char32)

theorem polymod_append (values : List Nat) (v : Nat) :
    polymod (values ++ [v]) = polymodStep (polymod values) v := by
  simp [polymod]

@[step]
theorem encoder_push_spec (e : Encoder) (value : U8) (values : List Nat) (h : Taken e values)
    (small : value.val < 32) (room : values.length < 87) :
    core_rs.address.Encoder.push e value ⦃ e' => Taken e' (values ++ [value.val]) ⦄ := by
  unfold core_rs.address.Encoder.push
  obtain ⟨ h1, h2 ⟩ := h
  step as ⟨ c, hc ⟩
  step as ⟨ i, hi ⟩
  have hi : i.val = value.val := by scalar_tac
  step as ⟨ b, hb ⟩
  step with text_push_spec e.text b _ h2 (by simp [ascii]; omega) as ⟨ t, ht ⟩
  refine ⟨ ?_, ?_ ⟩
  · rw [hc, h1, ← List.append_assoc, polymod_append]
  · have := char_is value.val small b (by simp only [hb, hi])
    rw [this] at ht
    simpa using ht

theorem push_program_loop_spec (iter : core.ops.range.Range Usize) (e : Encoder)
    (program : Slice U8) (values : List Nat) (small : program.val.length ≤ 40)
    (last : iter.end.val = (program.val.length * 8 + 4) / 5) (room : values.length ≤ 1)
    (le : iter.start.val ≤ iter.end.val)
    (h : Taken e (values ++ (fiveBitGroups (Meaning.bytes program.val)).take iter.start.val)) :
    core_rs.address.Encoder.push_program_loop iter e program ⦃ e' =>
      Taken e' (values ++ fiveBitGroups (Meaning.bytes program.val)) ⦄ := by
  unfold core_rs.address.Encoder.push_program_loop
  have len := groups_length (Meaning.bytes program.val)
  rw [bytes_length] at len
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ v, hv, hv' ⟩
    have fits : (values ++ (fiveBitGroups (Meaning.bytes program.val)).take
        iter.start.val).length < 87 := by
      rw [List.length_append, List.length_take]; omega
    step with encoder_push_spec e v _ h hv' fits as ⟨ e', h' ⟩
    refine push_program_loop_spec iter' e' program values small (by rw [he, last]) room
      (by rw [he, hs]; omega) ?_
    have lt : iter.start.val < (fiveBitGroups (Meaning.bytes program.val)).length := by omega
    rw [hs, List.take_add_one, List.getElem?_eq_getElem lt]
    rw [hv, getElem!_pos (fiveBitGroups (Meaning.bytes program.val)) _ lt] at h'
    simpa using h'
  · simp only [WP.spec_ok]
    rwa [List.take_of_length_le (by omega)] at h
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem finish_loop0_spec (iter : core.ops.range.Range Usize) (check : U32) (values : List Nat)
    (last : iter.end.val = 6) (le : iter.start.val ≤ 6)
    (h : word check = polymod (values ++ List.replicate iter.start.val 0)) :
    core_rs.address.Encoder.finish_loop0 iter check ⦃ r =>
      word r = polymod (values ++ [0, 0, 0, 0, 0, 0]) ⦄ := by
  unfold core_rs.address.Encoder.finish_loop0
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ c, hc ⟩
    refine finish_loop0_spec iter' c values (by rw [he, last]) (by omega) ?_
    rw [hc, h, hs, List.replicate_succ', ← List.append_assoc, polymod_append]
  · simp only [WP.spec_ok]
    have : iter.start.val = 6 := by omega
    rw [this] at h; exact h
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

/-- The characters of a checksum, one by one. -/
def checkChar (check : BitVec 32) (i : Nat) : UInt8 :=
  char32 ((check >>> (5 * (5 - i))) &&& 31).toNat

theorem finish_loop1_spec (iter : core.ops.range.Range Usize) (t : Text) (check : U32)
    (s : List UInt8) (last : iter.end.val = 6) (le : iter.start.val ≤ 6) (room : s.length ≤ 84)
    (h : Holds t (s ++ ((List.range 6).take iter.start.val).map (checkChar (word check)))) :
    core_rs.address.Encoder.finish_loop1 iter t check ⦃ r =>
      Holds r (s ++ (List.range 6).map (checkChar (word check))) ⦄ := by
  unfold core_rs.address.Encoder.finish_loop1
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ i1, h1 ⟩
    step as ⟨ i2, h2 ⟩
    step as ⟨ i3, h3, h3' ⟩
    step as ⟨ i4, h4, h4' ⟩
    step as ⟨ i5, h5 ⟩
    have small : i4.val < 32 := by
      rw [h4]; show i3.val &&& 31 < 32
      rw [show 31 = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    have h5 : i5.val = i4.val := by scalar_tac
    step as ⟨ b, hb ⟩
    step with text_push_spec t b _ h (by simp; omega) as ⟨ t', ht ⟩
    refine finish_loop1_spec iter' t' check s (by rw [he, last]) (by omega) room ?_
    have w1 : word i3 = word check >>> i2.val := h3'
    have w2 : word i4 = word i3 &&& 31#32 := h4'
    have value : i4.val = ((word check >>> (5 * (5 - iter.start.val))) &&& 31#32).toNat := by
      have e : i2.val = 5 * (5 - iter.start.val) := by scalar_tac
      rw [← e, ← w1, ← w2]; rfl
    have := char_is i4.val small b (by simp only [hb, h5])
    rw [this, value] at ht
    rw [hs, List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
    simpa [checkChar] using ht
  · simp only [WP.spec_ok]
    have : iter.start.val = 6 := by omega
    rw [this] at h; exact h
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem encoder_finish_spec (e : Encoder) (const : U32) (values : List Nat) (h : Taken e values)
    (room : values.length ≤ 65) :
    core_rs.address.Encoder.finish e const ⦃ t =>
      Holds t (bech32 (word const) (ascii "tb") values) ⦄ := by
  unfold core_rs.address.Encoder.finish
  step with finish_loop0_spec { start := 0#usize, «end» := 6#usize } e.check
    (hrpExpand (ascii "tb") ++ values) rfl (by simp) (by simpa using h.1) as ⟨ c, hc ⟩
  step as ⟨ check, h1, h1' ⟩
  have w : word check = word c ^^^ word const := h1'
  apply WP.spec_mono (finish_loop1_spec { start := 0#usize, «end» := 6#usize } e.text check
    (ascii "tb1" ++ values.map char32) rfl (by simp) (by simp [ascii]; omega) (by simpa using h.2))
  intro t ht
  have e : bech32 (word const) (ascii "tb") values = (ascii "tb1" ++ values.map char32) ++
      (List.range 6).map (checkChar (word check)) := by
    rw [w, hc]
    simp only [bech32, bech32Checksum, List.map_append, List.map_map, ← List.append_assoc]
    rfl
  rw [e]
  exact ht

theorem constant0 : word core_rs.address.BECH32_CONSTANT = 1 := by
  unfold core_rs.address.BECH32_CONSTANT
  rfl

theorem constant1 : word core_rs.address.BECH32M_CONSTANT = 0x2bc830a3 := by
  unfold core_rs.address.BECH32M_CONSTANT
  rfl

@[step]
theorem segwit_spec (version : U8) (program : Slice U8) (hv : version.val ≤ 16)
    (small : program.val.length ≤ 40) :
    core_rs.address.segwit version program ⦃ t =>
      Holds t (segwitAddress version.val (Meaning.bytes program.val)) ⦄ := by
  unfold core_rs.address.segwit
  step as ⟨ c1, h1 ⟩
  step as ⟨ c2, h2 ⟩
  step as ⟨ c3, h3 ⟩
  step as ⟨ c4, h4 ⟩
  step as ⟨ c5, h5 ⟩
  step as ⟨ t0, h6 ⟩
  step with text_push_spec t0 _ [] h6 (by simp) as ⟨ t1, h7 ⟩
  step with text_push_spec t1 _ _ h7 (by simp) as ⟨ t2, h8 ⟩
  step with text_push_spec t2 _ _ h8 (by simp) as ⟨ t3, h9 ⟩
  have start : Taken { text := t3, check := c5 } [] := by
    refine ⟨ ?_, h9 ⟩
    rw [h5, h4, h3, h2, h1]; rfl
  step with encoder_push_spec _ version [] start (by omega) (by simp) as ⟨ e1, h10 ⟩
  have count := groups_length (Meaning.bytes program.val)
  rw [bytes_length] at count
  have all : core_rs.address.Encoder.push_program e1 program ⦃ e2 =>
      Taken e2 (version.val :: fiveBitGroups (Meaning.bytes program.val)) ⦄ := by
    unfold core_rs.address.Encoder.push_program
    step as ⟨ n, hn ⟩
    step as ⟨ n1, hn1 ⟩
    step as ⟨ n2, hn2 ⟩
    exact push_program_loop_spec { start := 0#usize, «end» := n2 } e1 program [version.val] small
      (by simp only [hn2, hn1, hn]; rfl) (by simp) (by simp) (by simpa using h10)
  step with all as ⟨ e2, h11 ⟩
  have pick : (if version = 0#u8 then ok core_rs.address.BECH32_CONSTANT
      else ok core_rs.address.BECH32M_CONSTANT) ⦃ c =>
        word c = segwitConstant version.val ⦄ := by
    split
    · rename_i h
      simp only [WP.spec_ok, h, constant0]; rfl
    · rename_i h
      have : version.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
      simp only [WP.spec_ok, constant1, segwitConstant, this, ite_false]
  step with pick as ⟨ c, hc ⟩
  step with encoder_finish_spec e2 c _ h11 (by simp [count]; omega) as ⟨ t, ht ⟩
  rw [hc] at ht
  exact ht

/-! ## Base58 -/

theorem ofBigEndian_append (l : List UInt8) (b : UInt8) :
    ofBigEndian (l ++ [b]) = ofBigEndian l * 256 + b.toNat := by
  simp only [ofBigEndian, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, ofLittleEndian]
  omega

theorem ofBigEndian_cons (b : UInt8) (l : List UInt8) :
    ofBigEndian (b :: l) = b.toNat * 256 ^ l.length + ofBigEndian l := by
  induction l using List.reverseRecOn with
  | nil => simp [ofBigEndian, ofLittleEndian]
  | append_singleton l x ih =>
    rw [← List.cons_append, ofBigEndian_append, ih, ofBigEndian_append, List.length_append,
      List.length_singleton, pow_succ]
    ring

theorem ofBigEndian_lt (l : List UInt8) : ofBigEndian l < 256 ^ l.length := by
  induction l with
  | nil => simp [ofBigEndian, ofLittleEndian]
  | cons b l ih =>
    rw [ofBigEndian_cons, List.length_cons, pow_succ]
    have := b.toNat_lt
    nlinarith

/-- The number that an array of bytes is, highest byte first. -/
def big (l : List U8) : Nat := ofBigEndian (Meaning.bytes l)

theorem big_cons (b : U8) (l : List U8) : big (b :: l) = b.val * 256 ^ l.length + big l := by
  simp [big, Meaning.bytes, ofBigEndian_cons, byte_toNat]

theorem divide_loop_spec (iter : core.ops.range.Range Usize) (number : Array U8 25#usize)
    (rest : Usize) (last : iter.end.val = 25) (le : iter.start.val ≤ 25) (small : rest.val < 58) :
    core_rs.address.divide_loop iter number rest ⦃ r number' =>
      let before := rest.val * 256 ^ (25 - iter.start.val) + big (number.val.drop iter.start.val)
      r.val = before % 58 ∧ number'.val.take iter.start.val = number.val.take iter.start.val ∧
        big (number'.val.drop iter.start.val) = before / 58 ⦄ := by
  unfold core_rs.address.divide_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ i1, h1 ⟩
    step as ⟨ b, h2 ⟩
    step as ⟨ i3, h3 ⟩
    have h3 : i3.val = b.val := by scalar_tac
    step as ⟨ part, h4 ⟩
    step as ⟨ q, h5 ⟩
    step as ⟨ q', h6 ⟩
    have h6 : q'.val = q.val := by scalar_tac
    step as ⟨ number1, h7 ⟩
    step as ⟨ rest1, h8 ⟩
    have lt : iter.start.val < 25 := by omega
    have start' : iter'.start.val = iter.start.val + 1 := hs
    apply WP.spec_mono (divide_loop_spec iter' number1 rest1 (by rw [he, last]) (by omega) (by omega))
    rintro ⟨ r, number' ⟩ hr
    simp only [WP.uncurry'_pair, start'] at hr ⊢
    obtain ⟨ hr1, hr2, hr3 ⟩ := hr
    have len : number.val.length = 25 := by simp
    have len' : number'.val.length = 25 := by simp
    have one : number.val.drop iter.start.val = b :: number.val.drop (iter.start.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), h2]
    have same : number1.val.drop (iter.start.val + 1) = number.val.drop (iter.start.val + 1) := by
      rw [h7, Array.set_val_eq, List.drop_set_of_lt (by omega)]
    have front : number1.val.take (iter.start.val + 1) = number.val.take iter.start.val ++ [q'] := by
      rw [h7, Array.set_val_eq, take_set_succ _ _ _ (by omega)]
    rw [front, List.take_add_one, List.getElem?_eq_getElem (by omega)] at hr2
    obtain ⟨ hr2, q_there ⟩ := List.append_inj hr2 (by simp)
    simp only [Option.toList_some, List.cons.injEq, and_true] at q_there
    have one' : number'.val.drop iter.start.val = q' :: number'.val.drop (iter.start.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), q_there]
    have pow : 256 ^ (25 - iter.start.val) = 256 * 256 ^ (25 - (iter.start.val + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have l1 : (number.val.drop (iter.start.val + 1)).length = 25 - (iter.start.val + 1) := by simp
    have l2 : (number'.val.drop (iter.start.val + 1)).length = 25 - (iter.start.val + 1) := by simp
    rw [same] at hr1 hr3
    rw [one, one', big_cons, big_cons, l1, l2, hr3, hr1, pow, h6]
    generalize 256 ^ (25 - (iter.start.val + 1)) = P
    generalize big (number.val.drop (iter.start.val + 1)) = X
    have whole : rest.val * (256 * P) + (b.val * P + X) = 58 * (q.val * P) + (rest1.val * P + X) := by
      have : rest.val * 256 + b.val = 58 * q.val + rest1.val := by omega
      calc _ = (rest.val * 256 + b.val) * P + X := by ring
        _ = _ := by rw [this]; ring
    rw [whole]
    exact ⟨ by omega, hr2, by omega ⟩
  · have : iter.start.val = 25 := by omega
    simp only [WP.spec_ok, WP.uncurry'_pair, this, Nat.sub_self, pow_zero, mul_one]
    rw [List.drop_of_length_le (by simp)]
    have zero : big [] = 0 := by simp [big, Meaning.bytes, ofBigEndian, ofLittleEndian]
    rw [zero]
    refine ⟨ by omega, trivial, by omega ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem divide_spec (number : Array U8 25#usize) :
    core_rs.address.divide number ⦃ r number' =>
      r.val = big number.val % 58 ∧ big number'.val = big number.val / 58 ⦄ := by
  unfold core_rs.address.divide
  apply WP.spec_mono (divide_loop_spec { start := 0#usize, «end» := 25#usize } number 0#usize rfl
    (by simp) (by simp))
  rintro ⟨ r, number' ⟩ h
  simpa using h

/-- The lowest `count` digits of a number to base 58, highest first. -/
def lowDigits : (count n : Nat) → List Nat
  | 0, _ => []
  | count + 1, n => lowDigits count (n / 58) ++ [n % 58]

theorem lowDigits_length (count n : Nat) : (lowDigits count n).length = count := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih => simp [lowDigits, ih]

/-- They are all digits if the number is neither too large nor too small. -/
theorem all_digits (count n : Nat) (h1 : 58 ^ count ≤ n) (h2 : n < 58 ^ (count + 1)) :
    base58Digits n = lowDigits (count + 1) n := by
  induction count generalizing n with
  | zero =>
    rw [base58Digits, ite_eq_right (by simp at h1; omega)]
    have : n / 58 = 0 := by simp at h2; omega
    rw [this, base58Digits, ite_eq_left rfl]; rfl
  | succ count ih =>
    have pos : 0 < 58 ^ (count + 1) := by positivity
    rw [base58Digits, ite_eq_right (by omega), ih (n / 58)]
    · rfl
    · rw [Nat.le_div_iff_mul_le (by decide), ← pow_succ]; exact h1
    · rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact h2

def char58 (d : Nat) : UInt8 := base58Alphabet[d]!

theorem alphabet_is : Meaning.bytes core_rs.address.BASE58.val = base58Alphabet := by
  simp only [core_rs.address.BASE58, Array.make]; rfl

theorem char58_is (i : Nat) (h : i < 58) (b : U8)
    (hb : b = core_rs.address.BASE58.val[i]'(by simpa using h)) : Meaning.byte b = char58 i := by
  have len : i < base58Alphabet.length := by rw [← alphabet_is, bytes_length]; simpa using h
  rw [char58, getElem!_pos base58Alphabet i len, hb]
  simp only [← alphabet_is, Meaning.bytes, List.getElem_map]

/-- The loop fills the first `length` places from the last one down. -/
theorem base58_loop_spec (iter : core.ops.range.Range Usize) (length : Usize)
    (number : Array U8 25#usize) (a : Array U8 90#usize) (last : iter.end = length)
    (le : iter.start.val ≤ length.val) (fits : length.val ≤ 90) :
    core_rs.address.base58_check_loop iter length number a ⦃ a' =>
      Meaning.bytes (a'.val.take length.val) =
        (lowDigits (length.val - iter.start.val) (big number.val)).map char58 ++
          Meaning.bytes ((a.val.take length.val).drop (length.val - iter.start.val)) ⦄ := by
  unfold core_rs.address.base58_check_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · rw [last] at hlt
    simp only
    step as ⟨ digit, number1, h1, h2 ⟩
    have small : digit.val < 58 := by omega
    step as ⟨ b, hb ⟩
    step as ⟨ i3, h3 ⟩
    step as ⟨ place, h4 ⟩
    step as ⟨ a1, h5 ⟩
    apply WP.spec_mono (base58_loop_spec iter' length number1 a1 (by rw [he, last]) (by omega) fits)
    intro a' h'
    obtain ⟨ n, hn ⟩ : ∃ n, length.val - iter.start.val = n + 1 := ⟨ place.val, by omega ⟩
    have place_is : place.val = n := by omega
    have hn' : length.val - iter'.start.val = n := by omega
    have there : n < (a.val.take length.val).length := by simp; omega
    have written : (a1.val.take length.val).drop n =
        b :: (a.val.take length.val).drop (n + 1) := by
      rw [h5, Array.set_val_eq, place_is, List.take_set,
        List.drop_eq_getElem_cons (by simpa using there), List.getElem_set_self,
        List.drop_set_of_lt (by omega)]
    rw [h', hn', hn, written, lowDigits, h2, List.map_append, List.append_assoc]
    congr 1
    have := char58_is digit.val small b hb
    simp only [Meaning.bytes, List.map_cons, List.map_nil, List.singleton_append]
    rw [this, h1]
  · simp only [WP.spec_ok]
    have : length.val - iter.start.val = 0 := by rw [last] at hge; omega
    rw [this]; rfl
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

/-- `length` is the number of digits for every number that starts with this version byte. -/
def DigitCount (version length : Nat) : Prop :=
  1 ≤ length ∧ length ≤ 90 ∧ 58 ^ (length - 1) ≤ version * 256 ^ 24 ∧
    (version + 1) * 256 ^ 24 ≤ 58 ^ length

@[step]
theorem base58_check_spec (version : U8) (payload : Slice U8) (length : Usize)
    (h20 : payload.val.length = 20) (count : DigitCount version.val length.val)
    (nonzero : version.val ≠ 0) :
    core_rs.address.base58_check version payload length ⦃ t =>
      Holds t (base58Check (Meaning.byte version :: Meaning.bytes payload.val)) ⦄ := by
  unfold core_rs.address.base58_check
  step as ⟨ number1, h1 ⟩
  step as ⟨ s, back, h2, h2', h_back ⟩
  have e1 : s.len = payload.len := by scalar_tac
  simp only [core.slice.Slice.copy_from_slice, e1, ite_true, Std.bind_ok]
  have n1 : number1.val = version :: List.replicate 24 0#u8 := by
    rw [h1, Array.set_val_eq]; rfl
  have n2 : (back payload).val = version :: (payload.val ++ List.replicate 4 0#u8) := by
    rw [h_back, n1]
    simp [List.setSlice!, h20]
  step as ⟨ front, h3 ⟩
  have h3 : front.val = version :: payload.val := by
    rw [h3, Array.val_to_slice, n2, List.slice]
    simp [h20]
  step as ⟨ check, h4 ⟩
  step as ⟨ s3, back1, h5, h5', h_back1 ⟩
  step as ⟨ four, h6, h6' ⟩
  have e2 : s3.len = four.len := by scalar_tac
  simp only [e2, ite_true, Std.bind_ok]
  step as ⟨ text, h7, h7' ⟩
  have four_is : Meaning.bytes four.val = (hash256 (Meaning.bytes front.val)).take 4 := by
    rw [h6, ← h4]; simp [List.slice, Meaning.bytes, Array.val_to_slice]
  have four_len : four.val.length = 4 := by scalar_tac
  have n3 : (back1 four).val = version :: (payload.val ++ four.val) := by
    rw [h_back1, n2]
    simp [List.setSlice!, h20, four_len]
  obtain ⟨ c1, c2, c3, c4 ⟩ := count
  step with base58_loop_spec { start := 0#usize, «end» := length } length (back1 four) text.bytes
    rfl (by simp) c2 as ⟨ a, ha ⟩
  -- The number, and how large it is.
  have number : big (back1 four).val =
      ofBigEndian ((Meaning.byte version :: Meaning.bytes payload.val) ++
        (hash256 (Meaning.byte version :: Meaning.bytes payload.val)).take 4) := by
    rw [big, n3]
    have : Meaning.bytes front.val = Meaning.byte version :: Meaning.bytes payload.val :=
      congrArg Meaning.bytes h3
    rw [this] at four_is
    rw [← four_is]
    simp only [Meaning.bytes, List.map_append, List.map_cons, List.cons_append]
  have tail_len : (payload.val ++ four.val).length = 24 := by simp [h20, four_len]
  have size : version.val * 256 ^ 24 ≤ big (back1 four).val ∧
      big (back1 four).val < (version.val + 1) * 256 ^ 24 := by
    have less := ofBigEndian_lt (Meaning.bytes (payload.val ++ four.val))
    rw [bytes_length, tail_len] at less
    have cut := big_cons version (payload.val ++ four.val)
    rw [tail_len, ← n3] at cut
    generalize 256 ^ 24 = unit at less cut ⊢
    rw [cut, Nat.add_mul, Nat.one_mul]
    exact ⟨ Nat.le_add_right _ _, Nat.add_lt_add_left less _ ⟩
  obtain ⟨ n, hn ⟩ : ∃ n, length.val = n + 1 := ⟨ length.val - 1, by omega ⟩
  have digits := all_digits n (big (back1 four).val)
    (by rw [hn] at c3; exact le_trans c3 size.1) (by rw [hn] at c4; exact lt_of_lt_of_le size.2 c4)
  have no_zero : (Meaning.byte version == 0) = false := by
    rw [beq_eq_false_iff_ne]
    exact fun e => nonzero (congrArg UInt8.toNat e)
  have all : Meaning.bytes (a.val.take length.val) =
      base58Check (Meaning.byte version :: Meaning.bytes payload.val) := by
    rw [ha]
    simp only [Nat.sub_zero, UScalar.ofNatCore_val_eq]
    rw [List.drop_of_length_le (by simp), base58Check, base58, ← number, digits, hn]
    simp [no_zero, Meaning.bytes, char58]
  refine ⟨ ?_, ?_, all ⟩
  · rw [← all, bytes_length]; simp; omega
  · rw [← all, bytes_length]; simp [c2]

/-! ## Which scripts have an address -/

theorem byte_at {l : List U8} {w : List UInt8} (h : Meaning.bytes l = w) (i : Nat)
    (hi : i < l.length) {x : UInt8} (hx : w[i]? = some x) : Meaning.byte l[i] = x := by
  subst h
  simpa [Meaning.bytes, List.getElem?_map, List.getElem?_eq_getElem hi] using hx

theorem byte_is (b : U8) (x : U8) : Meaning.byte b = Meaning.byte x ↔ b = x :=
  ⟨ fun h => byte_injective h, congrArg _ ⟩

/-- Cuts a list into its first `n` items, the next `k`, and the rest. -/
theorem in_three {α : Type} (l : List α) (n k : Nat) :
    l = l.take n ++ (List.slice n (n + k) l ++ l.drop (n + k)) := by
  rw [List.slice, Nat.add_sub_cancel_left, ← List.drop_drop, List.take_append_drop,
    List.take_append_drop]

theorem key_hash_shape (l : List U8) (len : l.length = 25) :
    (l[0] = 118#u8 ∧ l[1] = 169#u8 ∧ l[2] = 20#u8 ∧ l[23] = 136#u8 ∧ l[24] = 172#u8) ↔
      ∃ hash, hash.length = 20 ∧ Meaning.bytes l = p2pkh hash := by
  constructor
  · rintro ⟨ h0, h1, h2, h3, h4 ⟩
    refine ⟨ Meaning.bytes (List.slice 3 23 l), by simp [bytes_length, List.slice, len], ?_ ⟩
    conv_lhs => rw [in_three l 3 20]
    have front : l.take 3 = [118#u8, 169#u8, 20#u8] := by
      rw [← h0, ← h1, ← h2]
      apply List.ext_getElem (by simp [len])
      intro i hi _
      simp only [List.length_take] at hi
      have : i < 3 := by omega
      interval_cases i <;> simp
    have back : l.drop 23 = [136#u8, 172#u8] := by
      rw [← h3, ← h4, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
        List.drop_of_length_le (by omega)]
    rw [front, show 3 + 20 = 23 from rfl, back]
    simp only [Meaning.bytes, List.map_append, p2pkh, List.append_assoc]
    rfl
  · rintro ⟨ hash, h20, e ⟩
    refine ⟨ byte_injective (byte_at e 0 (by omega) rfl), byte_injective (byte_at e 1 (by omega) rfl),
      byte_injective (byte_at e 2 (by omega) rfl), byte_injective (byte_at e 23 (by omega) ?_),
      byte_injective (byte_at e 24 (by omega) ?_) ⟩ <;>
    · simp [p2pkh, List.getElem?_append, h20]; rfl

@[step]
theorem is_key_hash_spec (script : Slice U8) :
    core_rs.address.is_key_hash script ⦃ r =>
      r = true ↔ ∃ hash, hash.length = 20 ∧ Meaning.bytes script.val = p2pkh hash ⦄ := by
  unfold core_rs.address.is_key_hash
  simp only
  split
  · rename_i len
    have len : script.val.length = 25 := by scalar_tac
    rw [← key_hash_shape _ len]
    step as ⟨ b0, h0 ⟩
    split
    swap
    · simp_all
    step as ⟨ b1, h1 ⟩
    split
    swap
    · simp_all
    step as ⟨ b2, h2 ⟩
    split
    swap
    · simp_all
    step as ⟨ b3, h3 ⟩
    split
    swap
    · simp_all
    step as ⟨ b4, h4 ⟩
    simp_all
  · rename_i len
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨ hash, h20, e ⟩
    have := congrArg List.length e
    simp [bytes_length, p2pkh, h20] at this
    exact len (by scalar_tac)

theorem script_hash_shape (l : List U8) (len : l.length = 23) :
    (l[0] = 169#u8 ∧ l[1] = 20#u8 ∧ l[22] = 135#u8) ↔
      ∃ hash, hash.length = 20 ∧ Meaning.bytes l = p2sh hash := by
  constructor
  · rintro ⟨ h0, h1, h2 ⟩
    refine ⟨ Meaning.bytes (List.slice 2 22 l), by simp [bytes_length, List.slice, len], ?_ ⟩
    conv_lhs => rw [in_three l 2 20]
    have front : l.take 2 = [169#u8, 20#u8] := by
      rw [← h0, ← h1]
      apply List.ext_getElem (by simp [len])
      intro i hi _
      simp only [List.length_take] at hi
      have : i < 2 := by omega
      interval_cases i <;> simp
    have back : l.drop 22 = [135#u8] := by
      rw [← h2, List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
    rw [front, show 2 + 20 = 22 from rfl, back]
    simp only [Meaning.bytes, List.map_append, p2sh, List.append_assoc]
    rfl
  · rintro ⟨ hash, h20, e ⟩
    refine ⟨ byte_injective (byte_at e 0 (by omega) rfl), byte_injective (byte_at e 1 (by omega) rfl),
      byte_injective (byte_at e 22 (by omega) ?_) ⟩
    simp [p2sh, List.getElem?_append, h20]; rfl

@[step]
theorem is_script_hash_spec (script : Slice U8) :
    core_rs.address.is_script_hash script ⦃ r =>
      r = true ↔ ∃ hash, hash.length = 20 ∧ Meaning.bytes script.val = p2sh hash ⦄ := by
  unfold core_rs.address.is_script_hash
  simp only
  split
  · rename_i len
    have len : script.val.length = 23 := by scalar_tac
    rw [← script_hash_shape _ len]
    step as ⟨ b0, h0 ⟩
    split
    swap
    · simp_all
    step as ⟨ b1, h1 ⟩
    split
    swap
    · simp_all
    step as ⟨ b2, h2 ⟩
    simp_all
  · rename_i len
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨ hash, h20, e ⟩
    have := congrArg List.length e
    simp [bytes_length, p2sh, h20] at this
    exact len (by scalar_tac)

/-- The first byte of a witness program, for each version. -/
theorem version_byte (b : U8) (version : Nat) (h : version ≤ 16) :
    Meaning.byte b = UInt8.ofNat (if version = 0 then 0 else 0x50 + version) ↔
      b.val = if version = 0 then 0 else 0x50 + version := by
  rw [← UInt8.toNat_inj, byte_toNat, UInt8.toNat_ofNat']
  split <;> omega

theorem witness_shape (l : List U8) (version : Nat) (program : List UInt8)
    (valid : ValidProgram version program) (e : Meaning.bytes l = witnessScript version program) :
    ∃ (h : 4 ≤ l.length), l.length ≤ 42 ∧ l[1].val = l.length - 2 ∧
      l[0].val = (if version = 0 then 0 else 0x50 + version) ∧ program.length = l.length - 2 := by
  obtain ⟨ v1, v2, v3, v4 ⟩ := valid
  have len := congrArg List.length e
  simp only [bytes_length, witnessScript, List.length_append, List.length_cons,
    List.length_nil] at len
  refine ⟨ by omega, by omega, ?_, ?_, by omega ⟩
  · have := congrArg UInt8.toNat (byte_at e 1 (by omega) rfl)
    rw [byte_toNat, UInt8.toNat_ofNat'] at this
    omega
  · exact (version_byte _ _ v1).mp (byte_at e 0 (by omega) rfl)

@[step]
theorem witness_version_spec (script : Slice U8) :
    core_rs.address.witness_version script ⦃ r =>
      match r with
      | some v => ValidProgram v.val (Meaning.bytes (script.val.drop 2)) ∧
          Meaning.bytes script.val = witnessScript v.val (Meaning.bytes (script.val.drop 2)) ∧
          2 ≤ script.val.length
      | none => ∀ version program, ValidProgram version program →
          Meaning.bytes script.val ≠ witnessScript version program ⦄ := by
  unfold core_rs.address.witness_version
  simp only
  split
  · simp only [WP.spec_ok]
    intro version program valid e
    obtain ⟨ h, _ ⟩ := witness_shape _ _ _ valid e
    scalar_tac
  split
  · simp only [WP.spec_ok]
    intro version program valid e
    obtain ⟨ h, h', _ ⟩ := witness_shape _ _ _ valid e
    scalar_tac
  have long : 4 ≤ script.val.length := by scalar_tac
  have short : script.val.length ≤ 42 := by scalar_tac
  step as ⟨ b1, h1 ⟩
  step as ⟨ n, hn ⟩
  have hn : n.val = b1.val := by scalar_tac
  step as ⟨ m, hm ⟩
  split
  · rename_i other
    simp only [WP.spec_ok]
    intro version program valid e
    obtain ⟨ _, _, h, _ ⟩ := witness_shape _ _ _ valid e
    rw [← h1] at h
    scalar_tac
  rename_i same
  have b1_is : b1.val = script.val.length - 2 := by scalar_tac
  step as ⟨ b0, h0 ⟩
  -- If the first byte fits, the script is this witness program.
  have fits : ∀ v : Nat, v ≤ 16 → b0.val = (if v = 0 then 0 else 0x50 + v) →
      (v = 0 → script.val.length = 22 ∨ script.val.length = 34) →
      ValidProgram v (Meaning.bytes (script.val.drop 2)) ∧
        Meaning.bytes script.val = witnessScript v (Meaning.bytes (script.val.drop 2)) := by
    intro v small first zero
    have len : (Meaning.bytes (script.val.drop 2)).length = script.val.length - 2 := by
      rw [bytes_length, List.length_drop]
    refine ⟨ ⟨ small, by omega, by omega, fun h => by have := zero h; omega ⟩, ?_ ⟩
    have split : script.val = b0 :: b1 :: script.val.drop 2 := by
      rw [h0, h1, ← List.drop_eq_getElem_cons (by omega), ← List.drop_eq_getElem_cons (by omega),
        List.drop_zero]
    conv_lhs => rw [split]
    have e0 := (version_byte b0 v small).mpr first
    have e1 : Meaning.byte b1 = UInt8.ofNat (Meaning.bytes (script.val.drop 2)).length := by
      rw [← UInt8.toNat_inj, byte_toNat, UInt8.toNat_ofNat', len]; omega
    rw [witnessScript, ← e0, ← e1]; rfl
  have none_fits : (∀ v : Nat, v ≤ 16 → b0.val = (if v = 0 then 0 else 0x50 + v) → v = 0 ∧
      script.val.length ≠ 22 ∧ script.val.length ≠ 34) → ∀ version program,
      ValidProgram version program → Meaning.bytes script.val ≠ witnessScript version program := by
    intro no version program valid e
    obtain ⟨ _, _, _, h, len ⟩ := witness_shape _ _ _ valid e
    obtain ⟨ h, n1, n2 ⟩ := no version valid.1 (by rw [h0]; exact h)
    have := valid.2.2.2 h
    omega
  split
  · have zero := fits 0 (by omega) rfl
    split
    · simp only [WP.spec_ok]
      have := zero fun _ => .inl (by scalar_tac)
      exact ⟨ this.1, this.2, by omega ⟩
    split
    · simp only [WP.spec_ok]
      have := zero fun _ => .inr (by scalar_tac)
      exact ⟨ this.1, this.2, by omega ⟩
    · simp only [WP.spec_ok]
      apply none_fits
      intro v small first
      refine ⟨ ?_, by scalar_tac, by scalar_tac ⟩
      by_contra h
      rw [ite_eq_right h] at first
      exact absurd (first.symm.trans rfl : 0x50 + v = 0) (by omega)
  · rename_i nonzero
    have nonzero : b0.val ≠ 0 := fun e => nonzero (UScalar.eq_of_val_eq e)
    split
    · split
      · step as ⟨ v, hv ⟩
        have := fits v.val (by scalar_tac)
          (by rw [ite_eq_right (by scalar_tac)]; scalar_tac) (fun h => by scalar_tac)
        exact ⟨ this.1, this.2, by omega ⟩
      · simp only [WP.spec_ok]
        apply none_fits
        intro v small first
        split at first <;> scalar_tac
    · simp only [WP.spec_ok]
      apply none_fits
      intro v small first
      split at first <;> scalar_tac

/-- The text is the address of the script, and without one the script has none. -/
@[step]
theorem address_spec (script : Slice U8) :
    core_rs.address.address script ⦃ r =>
      match r with
      | .Ok t => ∃ text, IsAddress (Meaning.bytes script.val) text ∧ Holds t text
      | .Err _ => ∀ text, ¬ IsAddress (Meaning.bytes script.val) text ⦄ := by
  unfold core_rs.address.address
  step as ⟨ b, h1 ⟩
  split
  · rename_i yes
    obtain ⟨ hash, h20, e ⟩ := h1.mp yes
    have len : script.val.length = 25 := by
      rw [← bytes_length, e]; simp [p2pkh, h20]
    step as ⟨ s, h2 ⟩
    have hs : Meaning.bytes s.val = hash := by
      rw [h2, Meaning.bytes, List.slice, List.map_take, List.map_drop]
      show ((Meaning.bytes script.val).drop 3).take 20 = hash
      rw [e]; simp [p2pkh, h20]
    step with base58_check_spec core_rs.address.KEY_HASH s 34#usize
      (by rw [← bytes_length, hs, h20])
      (by simp only [core_rs.address.KEY_HASH, DigitCount]; norm_num)
      (by simp [core_rs.address.KEY_HASH]) as ⟨ t, ht ⟩
    rw [hs] at ht
    have v : Meaning.byte core_rs.address.KEY_HASH = 0x6f := by
      simp only [core_rs.address.KEY_HASH]; rfl
    rw [v] at ht
    exact ⟨ _, .inl ⟨ hash, h20, e, rfl ⟩, ht ⟩
  rename_i no1
  step as ⟨ b1, h2 ⟩
  split
  · rename_i yes
    obtain ⟨ hash, h20, e ⟩ := h2.mp yes
    have len : script.val.length = 23 := by
      rw [← bytes_length, e]; simp [p2sh, h20]
    step as ⟨ s, h3 ⟩
    have hs : Meaning.bytes s.val = hash := by
      rw [h3, Meaning.bytes, List.slice, List.map_take, List.map_drop]
      show ((Meaning.bytes script.val).drop 2).take 20 = hash
      rw [e]; simp [p2sh, h20]
    step with base58_check_spec core_rs.address.SCRIPT_HASH s 35#usize
      (by rw [← bytes_length, hs, h20])
      (by simp only [core_rs.address.SCRIPT_HASH, DigitCount]; norm_num)
      (by simp [core_rs.address.SCRIPT_HASH]) as ⟨ t, ht ⟩
    rw [hs] at ht
    have v : Meaning.byte core_rs.address.SCRIPT_HASH = 0xc4 := by
      simp only [core_rs.address.SCRIPT_HASH]; rfl
    rw [v] at ht
    exact ⟨ _, .inr (.inl ⟨ hash, h20, e, rfl ⟩), ht ⟩
  rename_i no2
  step as ⟨ version, h3 ⟩
  rcases version with _ | version
  · simp only [WP.spec_ok]
    rintro text (⟨ hash, h20, e, - ⟩ | ⟨ hash, h20, e, - ⟩ | ⟨ v, p, valid, e, - ⟩)
    · exact no1 (h1.mpr ⟨ hash, h20, e ⟩)
    · exact no2 (h2.mpr ⟨ hash, h20, e ⟩)
    · exact h3 v p valid e
  · obtain ⟨ valid, e, long ⟩ := h3
    simp only
    step as ⟨ s, h4 ⟩
    have hs : s.val = script.val.drop 2 := by simp [h4]
    have len := valid.2.2.1
    rw [bytes_length, ← hs] at len
    step with segwit_spec version s valid.1 len as ⟨ t, ht ⟩
    rw [hs] at ht
    exact ⟨ _, .inr (.inr ⟨ version.val, _, valid, e, rfl ⟩), ht ⟩

/-- A script has at most one address. -/
theorem address_unique {script text text' : List UInt8} (h : IsAddress script text)
    (h' : IsAddress script text') : text = text' := by
  have key (hash : List UInt8) : (p2pkh hash)[0]? = some 0x76 := rfl
  have scr (hash : List UInt8) : (p2sh hash)[0]? = some 0xa9 := rfl
  have wit (version : Nat) (program : List UInt8) : (witnessScript version program)[0]? =
      some (UInt8.ofNat (if version = 0 then 0 else 0x50 + version)) := rfl
  -- The first byte of a witness program differs from the other two, and gives the version.
  have first : ∀ v ≤ 16, UInt8.ofNat (if v = 0 then 0 else 0x50 + v) ≠ 0x76 ∧
      UInt8.ofNat (if v = 0 then 0 else 0x50 + v) ≠ 0xa9 := by decide
  have version : ∀ v ≤ 16, ∀ w ≤ 16, UInt8.ofNat (if v = 0 then 0 else 0x50 + v) =
      UInt8.ofNat (if w = 0 then 0 else 0x50 + w) → v = w := by decide
  rcases h with ⟨ a, -, e, rfl ⟩ | ⟨ a, -, e, rfl ⟩ | ⟨ v, a, good, e, rfl ⟩ <;>
  rcases h' with ⟨ b, -, e', rfl ⟩ | ⟨ b, -, e', rfl ⟩ | ⟨ w, b, good', e', rfl ⟩ <;>
  rw [e] at e'
  · rw [show a = b by simpa [p2pkh] using e']
  · have := congrArg (·[0]?) e'
    simp [key, scr] at this
  · have := congrArg (·[0]?) e'
    simp only [key, wit, Option.some.injEq] at this
    exact absurd this.symm (first w good'.1).1
  · have := congrArg (·[0]?) e'
    simp [key, scr] at this
  · rw [show a = b by simpa [p2sh] using e']
  · have := congrArg (·[0]?) e'
    simp only [scr, wit, Option.some.injEq] at this
    exact absurd this.symm (first w good'.1).2
  · have := congrArg (·[0]?) e'
    simp only [key, wit, Option.some.injEq] at this
    exact absurd this (first v good.1).1
  · have := congrArg (·[0]?) e'
    simp only [scr, wit, Option.some.injEq] at this
    exact absurd this (first v good.1).2
  · have := congrArg (·[0]?) e'
    simp only [wit, Option.some.injEq] at this
    rw [version v good.1 w good'.1 this, show a = b from congrArg (List.drop 2) e']

end Proofs
