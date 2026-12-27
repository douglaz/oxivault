import OxivaultSigner.Proofs.Image

/-! # From the file into the outer memory, and back -/

open Aeneas Aeneas.Std Result
open Spec Spec.Firmware
open core_rs.updater (Updater Stores)
open core_rs.image (Reading)
open Meaning (bytes byte)

namespace Proofs

/-- What the first bytes of a file of this size say about the image. -/
def inside (file : List UInt8) (size : Nat) : List UInt8 := (file.take (size - 16)).drop 293

theorem inside_length (file : List UInt8) (size : Nat) :
    (inside file size).length = min (size - 16) file.length - 293 := by simp [inside]

theorem inside_more (file : List UInt8) (size : Nat) (b : UInt8) :
    inside (file ++ [b]) size =
      if 293 ≤ file.length ∧ file.length < size - 16 then inside file size ++ [b]
      else inside file size := by
  unfold inside
  split
  · rename_i h
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length h.1]
  · rename_i h
    by_cases early : file.length < 293
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    · rw [List.take_append_of_le_length (by omega)]

/-- An updater that has taken in this much of a file of this size. -/
structure Filing (u : Updater) (size : Nat) (file : List UInt8) : Prop where
  took : Took u.file file
  whole : u.file.size.val = size
  sent : Read u.sent (inside file size)
  word : bytes (u.word.val.take ((inside file size).length % 4)) =
    (inside file size).drop (4 * ((inside file size).length / 4))
  back : Read u.back []

/-- The words after the first `before` words of the image. -/
structure Out (words : Array U32 128#usize) (count : Usize) (before : Nat) (image : List UInt8) :
    Prop where
  number : before + count.val = image.length / 4
  words : ∀ j < count.val, (words.val[j]?).map (fun w => littleEndian 4 w.val) =
    some (part image (4 * (before + j)) 4)

theorem part_more (image more : List UInt8) (i n : Nat) (h : i + n ≤ image.length) :
    part (image ++ more) i n = part image i n := by
  rw [part, part, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem Out.more {words count before image} (h : Out words count before image) (b : UInt8)
    (not_full : image.length % 4 ≠ 3) : Out words count before (image ++ [b]) := by
  have := h.number
  refine ⟨ by simp only [List.length_append, List.length_singleton]; omega, fun j lt => ?_ ⟩
  rw [h.words j lt, part_more _ _ _ _ (by omega)]

theorem word_bytes {w : U32} {word : Array U8 4#usize}
    (h : w.bv = (core.num.U32.from_le_bytes word).bv) : littleEndian 4 w.val = bytes word.val := by
  have := (fromLE_toNat (word.val.map U8.bv)).2
  have len : (bytes word.val).length = 4 := by simp [bytes]
  have e : w.val = ofLittleEndian (bytes word.val) := by
    refine (UScalar.bv_toNat w).symm.trans ((congrArg BitVec.toNat h).trans ?_)
    simp only [core.num.U32.from_le_bytes, BitVec.toNat_cast]
    exact this.trans (by rw [bytes, List.map_map]; rfl)
  rw [e]
  have := Derive.littleEndian_of (bytes word.val)
  rwa [len] at this

theorem take_byte_spec (u : Updater) (b : U8) (words : Array U32 128#usize) (count : Usize)
    (size before : Nat) (file : List UInt8) (h : Filing u size file) (more : file.length < size)
    (out : Out words count before (inside file size)) (room : count.val < 128 ∨
      (inside file size).length % 4 ≠ 3) :
    Updater.take_byte u b words count ⦃ count' u' words' =>
      Filing u' size (file ++ [byte b]) ∧ u'.step = u.step ∧
        Out words' count' before (inside (file ++ [byte b]) size) ⦄ := by
  have most : size < 2 ^ 32 := by have := h.whole; have := u.file.size.hBounds; scalar_tac
  unfold Updater.take_byte
  step with unwrap_byte_spec u.file b file h.took (by rw [h.whole]; exact more) as ⟨ o, f, hf, h_size, ho ⟩
  rw [h.whole] at ho
  subst ho
  have len := inside_length file size
  split
  · rename_i none_
    have out_ : ¬ (293 ≤ file.length ∧ file.length < size - 16) := by
      intro c; simp [c] at none_
    simp only [WP.spec_ok, WP.uncurry'_pair]
    rw [inside_more, if_neg out_]
    refine ⟨ ⟨ hf, by rw [h_size]; exact h.whole, ?_, ?_, h.back ⟩, trivial, out ⟩
    · rw [inside_more, if_neg out_]; exact h.sent
    · rw [inside_more, if_neg out_]; exact h.word
  · rename_i b1 some_
    have in_ : 293 ≤ file.length ∧ file.length < size - 16 := by
      by_contra c; simp [c] at some_
    obtain rfl : b = b1 := by simpa [in_] using some_
    have now := inside_more file size (byte b)
    rw [if_pos in_] at now
    have sent := h.sent.length
    step as ⟨ i, hi ⟩
    step as ⟨ place, h_place ⟩
    have h_place : place.val = (inside file size).length % 4 := by
      rw [h_place, U32.cast_Usize_val_eq, hi, sent]
    step as ⟨ old, back, h_old, h_back ⟩
    step with reading_add_spec _ b _ h.sent (by omega) as ⟨ r, hr ⟩
    simp only [h_back]
    generalize h_word : u.word.set place b = word
    have filled_ : bytes (word.val.take ((inside file size).length % 4 + 1)) =
        (inside file size ++ [byte b]).drop (4 * ((inside file size).length / 4)) := by
      rw [List.drop_append_of_le_length (by omega), ← h.word, ← h_word, Array.set_val_eq, h_place,
        take_set_succ _ _ _ (by simp; omega)]
      simp [bytes]
    have len' : (inside file size ++ [byte b]).length = (inside file size).length + 1 := by simp
    split
    · rename_i three
      have three : (inside file size).length % 4 = 3 := by rw [← h_place, three]; rfl
      have room := room.resolve_right (by simpa using three)
      have := out.number
      step as ⟨ w, hw ⟩
      step as ⟨ words1, h_words1 ⟩
      step as ⟨ count1, h_count1 ⟩
      rw [now]
      refine ⟨ ⟨ hf, by rw [h_size]; exact h.whole, by rw [now]; exact hr, ?_, h.back ⟩, ?_ ⟩
      · rw [now, len', show ((inside file size).length + 1) % 4 = 0 by omega,
          List.drop_eq_nil_of_le (by omega)]
        rfl
      · refine ⟨ by rw [len']; omega, fun j lt => ?_ ⟩
        rw [h_words1, Array.set_val_eq, List.getElem?_set]
        by_cases e : count.val = j
        · subst e
          rw [if_pos rfl, if_pos (by simp; omega), Option.map_some, word_bytes hw]
          congr 1
          have := filled_
          rw [three, List.take_of_length_le (by simp)] at this
          rw [this, part, show before + count.val = (inside file size).length / 4 by omega,
            List.take_of_length_le (by simp; omega)]
        · rw [if_neg e, out.words j (by omega), part_more _ _ _ _ (by omega)]
    · rename_i less
      have less : (inside file size).length % 4 ≠ 3 := fun e =>
        less (UScalar.eq_of_val_eq (h_place.trans e))
      simp only [WP.spec_ok, WP.uncurry'_pair]
      rw [now]
      refine ⟨ ⟨ hf, by rw [h_size]; exact h.whole, by rw [now]; exact hr, ?_, h.back ⟩, trivial,
        out.more _ less ⟩
      rw [now, len', show ((inside file size).length + 1) % 4 = (inside file size).length % 4 + 1 by omega,
        show ((inside file size).length + 1) / 4 = (inside file size).length / 4 by omega]
      exact filled_

/-- The bytes that an iterator still has. -/
def rest (iter : core.slice.iter.Iter U8) : List UInt8 := bytes (iter.slice.val.drop iter.i)

theorem take_loop_spec (iter : core.slice.iter.Iter U8) (u : Updater) (words : Array U32 128#usize)
    (count : Usize) (size before : Nat) (file : List UInt8) (h : Filing u size file)
    (more : file.length + (rest iter).length ≤ size)
    (out : Out words count before (inside file size))
    (room : (inside file size).length + (rest iter).length ≤ 4 * before + 3 + 512) :
    Updater.take_loop iter u words count ⦃ u' words' count' =>
      Filing u' size (file ++ rest iter) ∧ u'.step = u.step ∧
        Out words' count' before (inside (file ++ rest iter) size) ⦄ := by
  unfold Updater.take_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, h1, h2 ⟩ | ⟨ hge, rfl ⟩
  · simp only
    have first : rest iter = byte iter.slice.val[iter.i] :: rest iter' := by
      rw [rest, rest, h1, h2, List.drop_eq_getElem_cons hlt]; rfl
    rw [first, List.length_cons] at more room
    have := out.number
    step with take_byte_spec u _ words count size before file h (by omega) out (by omega)
      as ⟨ count1, u1, words1, a, b, c ⟩
    have grown : (inside (file ++ [byte iter.slice.val[iter.i]]) size).length ≤
        (inside file size).length + 1 := by
      rw [inside_length, inside_length]; simp; omega
    have := take_loop_spec iter' u1 words1 count1 size before _ a (by simp; omega) c (by omega)
    rw [first, List.append_cons, ← b]
    exact this
  · have none_ : rest iter = [] := by rw [rest, List.drop_eq_nil_of_le hge]; rfl
    simp only [WP.spec_ok, WP.uncurry'_pair]
    rw [none_, List.append_nil]
    exact ⟨ h, trivial, out ⟩
termination_by iter.slice.val.length - iter.i
decreasing_by rw [h1, h2]; omega

end Proofs
