import OxivaultSigner.Generated.Codes
import OxivaultSigner.Meaning.Codes
import OxivaultSigner.Proofs.Address
import OxivaultSigner.Spec.Bbqr

/-! # Bytes as letters, and back

A letter stands for a value of four or five bits. -/

open Aeneas Aeneas.Std Result

namespace Proofs.Codes

open Spec

def width : Encoding → Nat
  | .hex => 4
  | .base32 | .zlib => 5

def alphabet : Encoding → List UInt8
  | .hex => base16Alphabet
  | .base32 | .zlib => base32Alphabet

/-- The values of the letters for some bytes. -/
def values : Encoding → List UInt8 → List Nat
  | .hex, data => data.flatMap fun b => [b.toNat / 16, b.toNat % 16]
  | .base32, data | .zlib, data => fiveBitGroups data

theorem write_eq (e : Encoding) (data : List UInt8) :
    e.write data = (values e data).map fun v => (alphabet e)[v]! := by
  cases e
  · simp [Encoding.write, base16, values, alphabet, List.map_flatMap]
  · rfl
  · rfl

/-- The byte at position `i`, from the values. -/
def byteFrom (w : Nat) (v : List Nat) (i : Nat) : Nat :=
  ((v.getD (8 * i / w) 0 * 2 ^ w + v.getD (8 * i / w + 1) 0) * 2 ^ w + v.getD (8 * i / w + 2) 0) /
    2 ^ (3 * w - 8 - 8 * i % w) % 256

/-! ## Two values for each byte -/

theorem halves_get (data : List UInt8) (k : Nat) :
    (data.flatMap fun b => [b.toNat / 16, b.toNat % 16]).getD k 0 =
      if k % 2 = 0 then (data.getD (k / 2) 0).toNat / 16 else (data.getD (k / 2) 0).toNat % 16 := by
  induction data generalizing k with
  | nil => simp
  | cons b data ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have h1 : (k + 2) / 2 = k / 2 + 1 := by omega
      have h2 : (k + 2) % 2 = k % 2 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ, h1, h2]
      exact ih k

theorem halves_length (data : List UInt8) :
    (data.flatMap fun b => [b.toNat / 16, b.toNat % 16]).length = 2 * data.length := by
  induction data with
  | nil => rfl
  | cons b data ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega

/-! ## Groups of five bits -/

theorem bit_lt (l : List UInt8) (k : Nat) : bitAt l k < 2 := Nat.mod_lt _ (by decide)

theorem groups_getD (data : List UInt8) (k : Nat) :
    (fiveBitGroups data).getD k 0 = 16 * bitAt data (5 * k) + 8 * bitAt data (5 * k + 1) +
      4 * bitAt data (5 * k + 2) + 2 * bitAt data (5 * k + 3) + bitAt data (5 * k + 4) := by
  by_cases h : k < (fiveBitGroups data).length
  · rw [List.getD_eq_getElem _ _ h, ← groups_get data k (by rwa [groups_length] at h),
      getElem!_pos (fiveBitGroups data) k h]
  · rw [List.getD_eq_default _ _ (by omega)]
    rw [groups_length] at h
    have none (t : Nat) : bitAt data (5 * k + t) = 0 := by
      rw [bitAt, List.getD_eq_default _ _ (by omega)]; simp
    have := none 0
    simp only [Nat.add_zero] at this
    simp [none, this]

theorem byte_bits (data : List UInt8) (i : Nat) :
    (data.getD i 0).toNat = 128 * bitAt data (8 * i) + 64 * bitAt data (8 * i + 1) +
      32 * bitAt data (8 * i + 2) + 16 * bitAt data (8 * i + 3) + 8 * bitAt data (8 * i + 4) +
      4 * bitAt data (8 * i + 5) + 2 * bitAt data (8 * i + 6) + bitAt data (8 * i + 7) := by
  have lt := (data.getD i 0).toNat_lt
  have h (t : Nat) (ht : t < 8) :
      bitAt data (8 * i + t) = (data.getD i 0).toNat / 2 ^ (7 - t) % 2 := by
    rw [bitAt, show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega]
  have h0 := h 0 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]
  generalize (data.getD i 0).toNat = b at *
  norm_num
  omega

/-! ## What holds for both -/

theorem values_length (e : Encoding) (data : List UInt8) :
    (values e data).length = (8 * data.length + width e - 1) / width e := by
  cases e
  · simp only [values, halves_length, width]; omega
  all_goals simp only [values, groups_length, width]; omega

theorem values_lt (e : Encoding) (data : List UInt8) (k : Nat) :
    (values e data).getD k 0 < 2 ^ width e := by
  cases e
  · simp only [values, halves_get, width]
    have := (data.getD (k / 2) 0).toNat_lt
    split <;> omega
  all_goals
    simp only [values, groups_getD, width]
    have h := bit_lt data
    have := h (5 * k); have := h (5 * k + 1); have := h (5 * k + 2); have := h (5 * k + 3)
    have := h (5 * k + 4)
    omega

/-- Reading gives the bytes that were written. -/
theorem read_back (e : Encoding) (data : List UInt8) (i : Nat) :
    byteFrom (width e) (values e data) i = (data.getD i 0).toNat := by
  have five : byteFrom 5 (fiveBitGroups data) i = (data.getD i 0).toNat := by
    obtain ⟨ q, r, rfl, hr ⟩ : ∃ q r, i = 5 * q + r ∧ r < 5 := ⟨ i / 5, i % 5, by omega, by omega ⟩
    -- Eight groups are five bytes. Everything happens in one such block, which starts at bit `40 * q`.
    let f (t : Nat) : Nat := bitAt data (40 * q + t)
    have small (t : Nat) : f t < 2 := bit_lt data _
    have group (k : Nat) : (fiveBitGroups data).getD (8 * q + k) 0 =
        16 * f (5 * k) + 8 * f (5 * k + 1) + 4 * f (5 * k + 2) + 2 * f (5 * k + 3) + f (5 * k + 4) := by
      rw [groups_getD, show 5 * (8 * q + k) = 40 * q + 5 * k by omega]
      simp only [f, Nat.add_assoc]
    have whole : (data.getD (5 * q + r) 0).toNat = 128 * f (8 * r) + 64 * f (8 * r + 1) +
        32 * f (8 * r + 2) + 16 * f (8 * r + 3) + 8 * f (8 * r + 4) + 4 * f (8 * r + 5) +
        2 * f (8 * r + 6) + f (8 * r + 7) := by
      rw [byte_bits, show 8 * (5 * q + r) = 40 * q + 8 * r by omega]
      simp only [f, Nat.add_assoc]
    rw [whole, byteFrom, show 8 * (5 * q + r) / 5 = 8 * q + 8 * r / 5 by omega,
      show 8 * (5 * q + r) % 5 = 8 * r % 5 by omega, Nat.add_assoc (8 * q), Nat.add_assoc (8 * q),
      group, group, group]
    clear_value f
    clear group whole
    interval_cases r <;>
      simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
        Nat.reducePow]
    all_goals
      have := small 0; have := small 1; have := small 2; have := small 3; have := small 4
      have := small 5; have := small 6; have := small 7; have := small 8; have := small 9
      have := small 10; have := small 11; have := small 12; have := small 13; have := small 14
      have := small 15; have := small 16; have := small 17; have := small 18; have := small 19
      have := small 20; have := small 21; have := small 22; have := small 23; have := small 24
      have := small 25; have := small 26; have := small 27; have := small 28; have := small 29
      have := small 30; have := small 31; have := small 32; have := small 33; have := small 34
      have := small 35; have := small 36; have := small 37; have := small 38; have := small 39
      have := small 40; have := small 41; have := small 42; have := small 43; have := small 44
      omega
  cases e
  · simp only [byteFrom, values, width, halves_get]
    rw [show 8 * i / 4 = 2 * i by omega, show 2 * i % 2 = 0 by omega, show 2 * i / 2 = i by omega,
      show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega,
      show (2 * i + 2) % 2 = 0 by omega, show (2 * i + 2) / 2 = i + 1 by omega,
      show 8 * i % 4 = 0 by omega]
    have h1 := (data.getD i 0).toNat_lt
    have h2 := (data.getD (i + 1) 0).toNat_lt
    generalize (data.getD i 0).toNat = b at *
    generalize (data.getD (i + 1) 0).toNat = b' at *
    simp only [ite_true, one_ne_zero, ite_false, Nat.reducePow, Nat.reduceMul,
      Nat.reduceSub]
    omega
  · exact five
  · exact five

/-- The bits behind the last byte are zero. -/
theorem padding (e : Encoding) (data : List UInt8) (some : data ≠ []) :
    (values e data).getD ((values e data).length - 1) 0 %
      2 ^ ((values e data).length * width e % 8) = 0 := by
  have pos := List.length_pos_iff.mpr some
  have five : (fiveBitGroups data).getD ((fiveBitGroups data).length - 1) 0 %
      2 ^ ((fiveBitGroups data).length * 5 % 8) = 0 := by
    rw [groups_length, groups_getD]
    have behind (t : Nat) (h : 8 * data.length ≤ 5 * ((data.length * 8 + 4) / 5 - 1) + t) :
        bitAt data (5 * ((data.length * 8 + 4) / 5 - 1) + t) = 0 := by
      rw [bitAt, List.getD_eq_default _ _ (by omega)]; simp
    obtain ⟨ p, hp, lt ⟩ : ∃ p, 5 * ((data.length * 8 + 4) / 5) = 8 * data.length + p ∧ p < 5 :=
      ⟨ 5 * ((data.length * 8 + 4) / 5) - 8 * data.length, by omega, by omega ⟩
    rw [show (data.length * 8 + 4) / 5 * 5 % 8 = p by omega]
    interval_cases p
    · simp [Nat.mod_one]
    · rw [behind 4 (by omega)]; omega
    · rw [behind 4 (by omega), behind 3 (by omega)]; omega
    · rw [behind 4 (by omega), behind 3 (by omega), behind 2 (by omega)]; omega
    · rw [behind 4 (by omega), behind 3 (by omega), behind 2 (by omega), behind 1 (by omega)]; omega
  cases e
  · have : (values .hex data).length * width .hex % 8 = 0 := by
      simp only [values, halves_length, width]; omega
    rw [this]; simp [Nat.mod_one]
  · exact five
  · exact five

/-- The bytes that some values stand for. -/
def bytesFrom (w : Nat) (v : List Nat) : List UInt8 :=
  (List.range (v.length * w / 8)).map fun i => UInt8.ofNat (byteFrom w v i)

theorem bytesFrom_length (w : Nat) (v : List Nat) : (bytesFrom w v).length = v.length * w / 8 := by
  simp [bytesFrom]

theorem bytesFrom_getD (w : Nat) (v : List Nat) (i : Nat) (h : i < v.length * w / 8) :
    ((bytesFrom w v).getD i 0).toNat = byteFrom w v i := by
  rw [List.getD_eq_getElem _ _ (by rwa [bytesFrom_length])]
  simp only [bytesFrom, List.getElem_map, List.getElem_range, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem same_values {v v' : List Nat} (len : v.length = v'.length)
    (h : ∀ k < v.length, v.getD k 0 = v'.getD k 0) : v = v' := by
  apply List.ext_getElem len
  intro k h1 h2
  have := h k h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- The bit at position `k` of groups of five bits. -/
def groupBit (v : List Nat) (k : Nat) : Nat := v.getD (k / 5) 0 / 2 ^ (4 - k % 5) % 2

theorem bit_of_byte (v : List Nat) (lt : ∀ k, v.getD k 0 < 32) (i t : Nat) (ht : t < 8) :
    byteFrom 5 v i / 2 ^ (7 - t) % 2 = groupBit v (8 * i + t) := by
  obtain ⟨ q, r, rfl, hr ⟩ : ∃ q r, i = 5 * q + r ∧ r < 5 := ⟨ i / 5, i % 5, by omega, by omega ⟩
  let f (k : Nat) : Nat := v.getD (8 * q + k) 0
  have small (k : Nat) : f k < 32 := lt _
  have h1 : byteFrom 5 v (5 * q + r) = ((f (8 * r / 5) * 32 + f (8 * r / 5 + 1)) * 32 +
      f (8 * r / 5 + 2)) / 2 ^ (7 - 8 * r % 5) % 256 := by
    rw [byteFrom, show 8 * (5 * q + r) / 5 = 8 * q + 8 * r / 5 by omega,
      show 8 * (5 * q + r) % 5 = 8 * r % 5 by omega]
    simp only [f, Nat.add_assoc, Nat.reducePow, Nat.reduceMul, Nat.reduceSub]
  have h2 : groupBit v (8 * (5 * q + r) + t) = f ((8 * r + t) / 5) / 2 ^ (4 - (8 * r + t) % 5) % 2 := by
    rw [groupBit, show (8 * (5 * q + r) + t) / 5 = 8 * q + (8 * r + t) / 5 by omega,
      show (8 * (5 * q + r) + t) % 5 = (8 * r + t) % 5 by omega]
  rw [h1, h2]
  clear_value f
  have := small 0; have := small 1; have := small 2; have := small 3; have := small 4
  have := small 5; have := small 6; have := small 7; have := small 8
  interval_cases r <;> interval_cases t <;>
    simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub,
      Nat.reducePow] <;> omega

/-- Whatever values there are, if they stand for whole bytes and the rest is zero, then these bytes are
written as these values. -/
theorem written_back (e : Encoding) (v : List Nat) (lt : ∀ k, v.getD k 0 < 2 ^ width e)
    (fewer : v.length * width e % 8 < width e)
    (zero : v.getD (v.length - 1) 0 % 2 ^ (v.length * width e % 8) = 0) :
    values e (bytesFrom (width e) v) = v := by
  have five (lt : ∀ k, v.getD k 0 < 32) (fewer : v.length * 5 % 8 < 5)
      (zero : v.getD (v.length - 1) 0 % 2 ^ (v.length * 5 % 8) = 0) :
      fiveBitGroups (bytesFrom 5 v) = v := by
    have len : (fiveBitGroups (bytesFrom 5 v)).length = v.length := by
      rw [groups_length, bytesFrom_length]; omega
    have bit (k : Nat) (h : k < 5 * v.length) : bitAt (bytesFrom 5 v) k = groupBit v k := by
      by_cases h' : k / 8 < v.length * 5 / 8
      · rw [bitAt, bytesFrom_getD _ _ _ h', bit_of_byte v lt _ _ (Nat.mod_lt _ (by decide)),
          Nat.div_add_mod]
      · rw [bitAt, List.getD_eq_default _ _ (by rw [bytesFrom_length]; omega), groupBit,
          show k / 5 = v.length - 1 by omega]
        generalize v.getD (v.length - 1) 0 = x at *
        obtain ⟨ p, hp, small ⟩ : ∃ p, v.length * 5 % 8 = p ∧ p < 5 := ⟨ _, rfl, fewer ⟩
        rw [hp] at zero
        have : 5 ≤ k % 5 + p := by omega
        have : k % 5 < 5 := Nat.mod_lt _ (by decide)
        generalize k % 5 = t at *
        interval_cases p <;> interval_cases t <;> simp at zero ⊢ <;> omega
    refine same_values len fun k h => ?_
    rw [len] at h
    have := lt k
    rw [groups_getD, show 5 * k = 5 * k + 0 by rfl]
    simp only [Nat.add_assoc, Nat.zero_add]
    rw [bit _ (by omega), bit _ (by omega), bit _ (by omega), bit _ (by omega), bit _ (by omega)]
    have at_ (t : Nat) (h : t < 5) : groupBit v (5 * k + t) = v.getD k 0 / 2 ^ (4 - t) % 2 := by
      rw [groupBit, show (5 * k + t) / 5 = k by omega, show (5 * k + t) % 5 = t by omega]
    rw [at_ 0 (by decide), at_ 1 (by decide), at_ 2 (by decide), at_ 3 (by decide), at_ 4 (by decide)]
    generalize v.getD k 0 = x at *
    simp only [Nat.reduceSub, Nat.reducePow]
    omega
  cases e
  · simp only [width, Nat.reducePow] at lt fewer
    have len : (values .hex (bytesFrom 4 v)).length = v.length := by
      simp only [values, halves_length, bytesFrom_length]; omega
    refine same_values (v := values .hex (bytesFrom 4 v)) len fun k h => ?_
    rw [len] at h
    simp only [values, halves_get]
    obtain ⟨ i, r, rfl, hr ⟩ : ∃ i r, k = 2 * i + r ∧ r < 2 := ⟨ k / 2, k % 2, by omega, by omega ⟩
    rw [show (2 * i + r) / 2 = i by omega, show (2 * i + r) % 2 = r by omega,
      bytesFrom_getD _ _ _ (by omega), byteFrom, show 8 * i % 4 = 0 by omega,
      show 8 * i / 4 = 2 * i by omega]
    have := lt (2 * i); have := lt (2 * i + 1); have := lt (2 * i + 2)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub]
    interval_cases r <;> simp only [Nat.add_zero, ite_true, one_ne_zero, ite_false] <;> omega
  · exact five lt fewer zero
  · exact five lt fewer zero

end Proofs.Codes
