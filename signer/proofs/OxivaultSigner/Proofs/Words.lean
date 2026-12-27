import OxivaultSigner.Proofs.Basic
import OxivaultSigner.Spec.Bytes

/-! # Words, and numbers written as bytes -/

open Aeneas Aeneas.Std Result
open Spec

namespace Proofs

@[simp] theorem byte_bv (b : U8) : (Meaning.byte b).toBitVec = b.bv := rfl

theorem bytes_length (s : List U8) : (Meaning.bytes s).length = s.length := by
  simp [Meaning.bytes]

theorem byte_injective : Function.Injective Meaning.byte := by
  intro a b h
  have : a.bv = b.bv := by simpa [Meaning.byte] using congrArg UInt8.toBitVec h
  exact UScalar.eq_of_val_eq (by simp only [UScalar.val, this])

theorem bytes_injective {a b : List U8} : Meaning.bytes a = Meaning.bytes b ↔ a = b :=
  (List.map_injective_iff.mpr byte_injective).eq_iff

@[simp] theorem littleEndian_length (count n : Nat) : (littleEndian count n).length = count := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih => simp [littleEndian, ih]

@[simp] theorem bigEndian_length (count n : Nat) : (bigEndian count n).length = count := by
  simp [bigEndian]

/-- Bytes as the tools' library reads them, lowest first. -/
theorem fromLE_toNat (bs : List (BitVec 8)) :
    littleEndian bs.length (BitVec.fromLEBytes bs).toNat = bs.map UInt8.ofBitVec ∧
      (BitVec.fromLEBytes bs).toNat = ofLittleEndian (bs.map UInt8.ofBitVec) := by
  induction bs with
  | nil => exact ⟨ rfl, rfl ⟩
  | cons b bs ih =>
    have e : (BitVec.fromLEBytes (b :: bs)).toNat = b.toNat + 256 * (BitVec.fromLEBytes bs).toNat := by
      have h1 := b.isLt
      have h2 := (BitVec.fromLEBytes bs).isLt
      have h3 : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
        rw [Nat.mul_add, pow_add]; ring
      have h4 : 1 ≤ 2 ^ (8 * bs.length) := Nat.one_le_two_pow
      simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        List.length_cons, h3]
      rw [Nat.mod_eq_of_lt (a := b.toNat) (by omega),
        Nat.mod_eq_of_lt (a := (BitVec.fromLEBytes bs).toNat) (by omega), Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm _ (2 ^ 8),
        ← Nat.two_pow_add_eq_or_of_lt (by omega)]
      omega
    have h1 := b.isLt
    refine ⟨ ?_, by rw [e, ih.2]; rfl ⟩
    simp only [List.length_cons, littleEndian, List.map_cons, e, List.cons.injEq]
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      apply UInt8.toNat_inj.mp
      simp
    · rw [show (b.toNat + 256 * (BitVec.fromLEBytes bs).toNat) / 256
        = (BitVec.fromLEBytes bs).toNat by omega]
      exact ih.1

/-- The library writes a word as the specification does. -/
theorem toLE {w : Nat} (count : Nat) (h : w = 8 * count) (x : BitVec w) :
    x.toLEBytes.map UInt8.ofBitVec = littleEndian count x.toNat := by
  induction count generalizing w with
  | zero => subst h; simp [BitVec.toLEBytes, littleEndian]
  | succ count ih =>
    subst h
    rw [BitVec.toLEBytes]
    simp only [littleEndian]
    rw [ite_eq_left (by omega), List.map_cons, ih (by omega)]
    congr 1
    · apply UInt8.toNat_inj.mp; simp
    · congr 1
      have := x.isLt
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt]
      rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add]
      convert this using 2
      omega

/-- A Rust word as the specification's word. -/
def word (x : U32) : BitVec 32 := x.bv

theorem word_def (x : U32) : word x = x.bv := rfl
theorem word_and (x y : U32) : word (x &&& y) = word x &&& word y := rfl
theorem word_or (x y : U32) : word (x ||| y) = word x ||| word y := rfl
theorem word_xor (x y : U32) : word (x ^^^ y) = word x ^^^ word y := rfl
theorem word_not (x : U32) : word (~~~x) = ~~~word x := rfl
theorem word_add (x y : U32) : word (core.num.U32.wrapping_add x y) = word x + word y := rfl
theorem word_right (x n : U32) :
    word (core.num.U32.rotate_right x n) = (word x).rotateRight n.val := rfl
theorem word_left (x n : U32) :
    word (core.num.U32.rotate_left x n) = (word x).rotateLeft n.val := rfl

/-- An array of words, as the specification's words. -/
def words {N : Usize} (a : Array U32 N) : List (BitVec 32) := a.val.map word

@[simp] theorem words_length {N : Usize} (a : Array U32 N) : (words a).length = N.val := by
  simp [words]

@[simp] theorem words_getElem {N : Usize} (a : Array U32 N) (i : Nat) (h : i < (words a).length) :
    (words a)[i] = word (a.val[i]'(by simpa [words] using h)) := by
  simp [words]

theorem words_getElem! {N : Usize} (a : Array U32 N) (i : Nat) (h : i < a.val.length) :
    (words a)[i]! = word a.val[i] := by
  rw [getElem!_pos _ _ (by simpa [words] using h), words_getElem]

@[simp] theorem words_set {N : Usize} (a : Array U32 N) (i : Usize) (x : U32) :
    words (a.set i x) = (words a).set i.val (word x) := by
  simp [words, Array.set_val_eq, List.map_set]

/-- Storing the next item makes the finished part one longer. -/
theorem take_set_succ {α : Type} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (by omega)]
  simp [h]

theorem take_four {α : Type} (l : List α) (n : Nat) (h : n + 3 < l.length) :
    (l.drop n).take 4 = [l[n], l[n + 1], l[n + 2], l[n + 3]] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    rcases i with _ | _ | _ | _ | i
    all_goals first | omega | simp

theorem four_items {α : Type} (a : Array α 4#usize) : ∃ w x y z, a.val = [w, x, y, z] := by
  have h := a.property
  match hl : a.val with
  | [w, x, y, z] => exact ⟨ w, x, y, z, rfl ⟩
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => rw [hl] at h; simp at h

/-- Replacing the items of a list one by one by what `f` makes of them. -/
theorem mix_set {α β : Type} (f : α → β → α) (l : List α) (m : List β) (i : Nat)
    (hl : i < l.length) (hm : i < m.length) :
    ((List.zipWith f l m).take i ++ l.drop i).set i (f l[i] m[i]) =
      (List.zipWith f l m).take (i + 1) ++ l.drop (i + 1) := by
  rw [List.set_append_right _ _ (by simp), List.take_add_one]
  have : i - min i (min l.length m.length) = 0 := by omega
  have cons : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hl
  simp only [List.length_take, List.length_zipWith, this, cons, List.set_cons_zero]
  simp [hl, hm]

theorem mix_get {α β : Type} (f : α → β → α) (l : List α) (m : List β) (i : Nat)
    (hl : i < l.length) (hm : i < m.length) :
    ((List.zipWith f l m).take i ++ l.drop i)[i]? = some l[i] := by
  rw [List.getElem?_append_right (by simp)]
  have : i - min i (min l.length m.length) = 0 := by omega
  simp [this, hl]

theorem be_word (l : List U8) (y : U32) (e : 8 * (l.map U8.bv).length = 32)
    (h : y.bv = (BitVec.fromBEBytes (l.map U8.bv)).cast e) :
    word y = BitVec.ofNat 32 (ofBigEndian (Meaning.bytes l)) := by
  apply BitVec.eq_of_toNat_eq
  rw [word_def]
  have h1 := y.bv.isLt
  have h2 := (fromLE_toNat (l.map U8.bv).reverse).2
  have : y.bv.toNat = ofBigEndian (Meaning.bytes l) := by
    rw [h, BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast, h2]
    simp only [ofBigEndian, Meaning.bytes, ← List.map_reverse, List.map_map]
    rfl
  rw [BitVec.toNat_ofNat, ← this, Nat.mod_eq_of_lt h1]

theorem le_word (l : List U8) (y : U32) (e : 8 * (l.map U8.bv).length = 32)
    (h : y.bv = (BitVec.fromLEBytes (l.map U8.bv)).cast e) :
    word y = BitVec.ofNat 32 (ofLittleEndian (Meaning.bytes l)) := by
  apply BitVec.eq_of_toNat_eq
  rw [word_def]
  have h1 := y.bv.isLt
  have h2 := (fromLE_toNat (l.map U8.bv)).2
  have : y.bv.toNat = ofLittleEndian (Meaning.bytes l) := by
    rw [h, BitVec.toNat_cast, h2]
    simp only [Meaning.bytes, List.map_map]
    rfl
  rw [BitVec.toNat_ofNat, ← this, Nat.mod_eq_of_lt h1]

/-- Word `t` of a block that is cut into pieces of four bytes. -/
theorem piece_four (block : Array U8 64#usize) (t : Nat) (h : t < 16) :
    (pieces 4 (Meaning.bytes block.val))[t]'(by simp [pieces, bytes_length]; omega) =
      Meaning.bytes [block.val[4 * t]'(by simp; omega), block.val[4 * t + 1]'(by simp; omega),
        block.val[4 * t + 2]'(by simp; omega), block.val[4 * t + 3]'(by simp; omega)] := by
  simp only [pieces, List.getElem_map, List.getElem_range]
  rw [take_four _ _ (by simp [bytes_length]; omega)]
  simp [Meaning.bytes]

/-! ## Words of 64 bits -/

namespace Long

/-- A Rust word as the specification's word. -/
def word (x : U64) : BitVec 64 := x.bv

theorem word_def (x : U64) : word x = x.bv := rfl
theorem word_and (x y : U64) : word (x &&& y) = word x &&& word y := rfl
theorem word_or (x y : U64) : word (x ||| y) = word x ||| word y := rfl
theorem word_xor (x y : U64) : word (x ^^^ y) = word x ^^^ word y := rfl
theorem word_not (x : U64) : word (~~~x) = ~~~word x := rfl
theorem word_add (x y : U64) : word (core.num.U64.wrapping_add x y) = word x + word y := rfl
theorem word_right (x : U64) (n : U32) :
    word (core.num.U64.rotate_right x n) = (word x).rotateRight n.val := rfl

/-- An array of words, as the specification's words. -/
def words {N : Usize} (a : Array U64 N) : List (BitVec 64) := a.val.map word

@[simp] theorem words_length {N : Usize} (a : Array U64 N) : (words a).length = N.val := by
  simp [words]

@[simp] theorem words_getElem {N : Usize} (a : Array U64 N) (i : Nat) (h : i < (words a).length) :
    (words a)[i] = word (a.val[i]'(by simpa [words] using h)) := by
  simp [words]

theorem words_getElem! {N : Usize} (a : Array U64 N) (i : Nat) (h : i < a.val.length) :
    (words a)[i]! = word a.val[i] := by
  rw [getElem!_pos _ _ (by simpa [words] using h), words_getElem]

@[simp] theorem words_set {N : Usize} (a : Array U64 N) (i : Usize) (x : U64) :
    words (a.set i x) = (words a).set i.val (word x) := by
  simp [words, Array.set_val_eq, List.map_set]

theorem be_word (l : List U8) (y : U64) (e : 8 * (l.map U8.bv).length = 64)
    (h : y.bv = (BitVec.fromBEBytes (l.map U8.bv)).cast e) :
    word y = BitVec.ofNat 64 (ofBigEndian (Meaning.bytes l)) := by
  apply BitVec.eq_of_toNat_eq
  rw [word_def]
  have h1 := y.bv.isLt
  have h2 := (fromLE_toNat (l.map U8.bv).reverse).2
  have : y.bv.toNat = ofBigEndian (Meaning.bytes l) := by
    rw [h, BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast, h2]
    simp only [ofBigEndian, Meaning.bytes, ← List.map_reverse, List.map_map]
    rfl
  rw [BitVec.toNat_ofNat, ← this, Nat.mod_eq_of_lt h1]

theorem take_eight {α : Type} (l : List α) (n : Nat) (h : n + 7 < l.length) :
    (l.drop n).take 8 = [l[n], l[n + 1], l[n + 2], l[n + 3], l[n + 4], l[n + 5], l[n + 6],
      l[n + 7]] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | omega | simp

/-- Word `t` of a block that is cut into pieces of eight bytes. -/
theorem piece_eight (block : Array U8 128#usize) (t : Nat) (h : t < 16) :
    (pieces 8 (Meaning.bytes block.val))[t]'(by simp [pieces, bytes_length]; omega) =
      Meaning.bytes [block.val[8 * t]'(by simp; omega), block.val[8 * t + 1]'(by simp; omega),
        block.val[8 * t + 2]'(by simp; omega), block.val[8 * t + 3]'(by simp; omega),
        block.val[8 * t + 4]'(by simp; omega), block.val[8 * t + 5]'(by simp; omega),
        block.val[8 * t + 6]'(by simp; omega), block.val[8 * t + 7]'(by simp; omega)] := by
  simp only [pieces, List.getElem_map, List.getElem_range]
  rw [take_eight _ _ (by simp [bytes_length]; omega)]
  simp [Meaning.bytes]

end Long

end Proofs
