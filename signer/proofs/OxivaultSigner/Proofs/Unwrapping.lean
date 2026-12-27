import OxivaultSigner.Meaning.Updater
import OxivaultSigner.Proofs.Equal
import OxivaultSigner.Proofs.Hash
import OxivaultSigner.Proofs.Loops

/-! # The bytes of a file, and its check sum -/

open Aeneas Aeneas.Std Result
open Spec Spec.Firmware
open core_rs.unwrapping (Unwrapper)
open Meaning (bytes byte)

namespace Proofs

/-! ## Numbers in an array of bytes -/

theorem part_length (l : List UInt8) (i n : Nat) (h : i + n ≤ l.length) :
    (part l i n).length = n := by
  simp [part]; omega

theorem part_four (l : List U8) (i : Nat) (h : i + 3 < l.length) :
    part (bytes l) i 4 = bytes [l[i], l[i + 1], l[i + 2], l[i + 3]] := by
  rw [part, take_four _ _ (by simp [bytes_length]; omega)]
  simp [bytes]

theorem number_of_four {y : U32} {a b c d : U8}
    (h : y.bv = (core.num.U32.from_le_bytes (Array.make 4#usize [a, b, c, d])).bv) :
    y.val = ofLittleEndian (bytes [a, b, c, d]) := by
  have := (fromLE_toNat [a.bv, b.bv, c.bv, d.bv]).2
  refine (UScalar.bv_toNat y).symm.trans ((congrArg BitVec.toNat h).trans ?_)
  simp only [core.num.U32.from_le_bytes, BitVec.toNat_cast]
  exact this

/-! ## The check sum -/

theorem last_bit (x : U32) : x &&& 1#u32 = 1#u32 ↔ x.bv.getLsbD 0 = true := by
  have e : (x &&& 1#u32).bv = x.bv &&& 1#32 := rfl
  have one : (1#u32 : U32).bv = 1#32 := rfl
  rw [UScalar.eq_equiv_bv_eq, e, one, BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases x.bv.getLsbD 0 <;> decide

theorem sum_loop_spec (range : core.ops.range.Range U32) (sum : U32)
    (le : range.start.val ≤ range.end.val) :
    core_rs.unwrapping.add_to_sum_loop range sum ⦃ r =>
      r.bv = shift^[range.end.val - range.start.val] sum.bv ⦄ := by
  unfold core_rs.unwrapping.add_to_sum_loop
  step as ⟨ o, range', h ⟩
  rcases h with ⟨ lt, rfl, h1, h2 ⟩ | ⟨ ge, rfl ⟩
  · simp only
    have same : range'.end.val = range.end.val := by rw [h2]
    step as ⟨ out, h_out ⟩
    obtain rfl := UScalar.eq_of_val_eq h_out
    step as ⟨ sum1, _, h_sum1 ⟩
    rw [show range.end.val - range.start.val = range'.end.val - range'.start.val + 1 by omega,
      Function.iterate_succ_apply]
    split
    · rename_i one
      step as ⟨ sum2, _, h_sum2 ⟩
      have next : shift sum.bv = sum2.bv := by
        rw [shift, if_pos ((last_bit _).mp one)]
        refine Eq.trans ?_ h_sum2.symm
        rw [h_sum1]
        rfl
      rw [next]
      exact sum_loop_spec range' sum2 (by omega)
    · rename_i zero
      have next : shift sum.bv = sum1.bv := by
        rw [shift, if_neg fun h => zero ((last_bit _).mpr h)]
        simp [h_sum1]
      rw [next]
      exact sum_loop_spec range' sum1 (by omega)
  · simp only [WP.spec_ok]
    rw [show range.end.val - range.start.val = 0 by omega]
    rfl
termination_by range.end.val - range.start.val

theorem crc_append (l : List UInt8) (b : UInt8) :
    crc (l ++ [b]) = shift^[8] (crc l ^^^ b.toBitVec.setWidth 32) := by
  simp [crc]

@[step]
theorem add_to_sum_spec (sum : U32) (b : U8) (l : List UInt8) (h : sum.bv = crc l) :
    core_rs.unwrapping.add_to_sum sum b ⦃ r => r.bv = crc (l ++ [byte b]) ⦄ := by
  unfold core_rs.unwrapping.add_to_sum
  step as ⟨ i, h_i ⟩
  step as ⟨ sum1, _, h_sum1 ⟩
  apply WP.spec_mono (sum_loop_spec _ _ (by simp))
  intro r hr
  refine hr.trans ?_
  rw [crc_append]
  refine congrArg shift^[8] (h_sum1.trans ?_)
  exact congrArg₂ (· ^^^ ·) h (by rw [h_i]; rfl)

/-! ## One byte after the other -/

/-- `u` has taken in exactly `file`, of a file that shall have `u.size` bytes. -/
structure Took (u : Unwrapper) (file : List UInt8) : Prop where
  taken : u.taken.val = file.length
  room : around ≤ u.size.val
  most : file.length ≤ u.size.val
  head : ∀ i < 293, i < file.length → (bytes u.head.val)[i]? = file[i]?
  tail : ∀ i < 16, u.size.val - 16 + i < file.length →
    (bytes u.tail.val)[i]? = file[u.size.val - 16 + i]?
  sum : u.sum.bv = crc (file.take (u.size.val - 4))

@[step]
theorem new_unwrapper_spec (size : U32) (room : around ≤ size.val) :
    Unwrapper.new size ⦃ u => Took u [] ∧ u.size = size ⦄ := by
  simp only [Unwrapper.new, WP.spec_ok]
  exact ⟨ { taken := rfl, room := room, most := Nat.zero_le _
            head := fun _ _ h => absurd h (Nat.not_lt_zero _)
            tail := fun _ _ h => absurd h (Nat.not_lt_zero _)
            sum := by simp only [List.take_nil]; rfl }, trivial ⟩

theorem head_val : core_rs.unwrapping.HEAD.val = 293 := by unfold core_rs.unwrapping.HEAD; rfl
theorem tail_val : core_rs.unwrapping.TAIL.val = 16 := by unfold core_rs.unwrapping.TAIL; rfl
theorem sum_val : core_rs.unwrapping.SUM.val = 4 := by unfold core_rs.unwrapping.SUM; rfl

theorem bytes_set (l : List U8) (i : Nat) (b : U8) :
    bytes (l.set i b) = (bytes l).set i (byte b) := by
  simp [bytes, List.map_set]

/-- An array holds the part of the file from `p` on, and the next byte goes to its place. -/
theorem filled {l : List U8} {file : List UInt8} {p k n : Nat} (b : U8) (len : l.length = n)
    (place : file.length = p + k) (room : k < n)
    (old : ∀ i < n, p + i < file.length → (bytes l)[i]? = file[p + i]?) :
    ∀ i < n, p + i < (file ++ [byte b]).length →
      (bytes (l.set k b))[i]? = (file ++ [byte b])[p + i]? := by
  intro i lt lt'
  simp only [List.length_append, List.length_singleton] at lt'
  rw [bytes_set, List.getElem?_set]
  by_cases h : k = i
  · subst h
    rw [if_pos rfl, if_pos (by simp [bytes_length]; omega), List.getElem?_append_right (by omega)]
    simp [place]
  · rw [if_neg h, old i lt (by omega), List.getElem?_append_left (by omega)]

@[step]
theorem unwrap_byte_spec (u : Unwrapper) (b : U8) (file : List UInt8) (h : Took u file)
    (more : file.length < u.size.val) :
    Unwrapper.add u b ⦃ o u' => Took u' (file ++ [byte b]) ∧ u'.size = u.size ∧
      o = if 293 ≤ file.length ∧ file.length < u.size.val - 16 then some b else none ⦄ := by
  obtain ⟨ taken, room, most, head, tail, sum ⟩ := h
  simp only [around] at room
  have hh := head_val
  have ht := tail_val
  have hs := sum_val
  have len : (file ++ [byte b]).length = file.length + 1 := by simp
  unfold Unwrapper.add
  step as ⟨ «at», h_at ⟩
  have h_at : «at».val = file.length := by rw [h_at, ← taken]; simp
  step as ⟨ i, h_i ⟩
  have h_i : i.val = u.size.val := by rw [h_i]; simp
  step as ⟨ t, h_t, _ ⟩
  step as ⟨ i1, h_i1, _ ⟩
  have new_sum : (if u.taken < i1 then core_rs.unwrapping.add_to_sum u.sum b else ok u.sum) ⦃ r =>
      r.bv = crc ((file ++ [byte b]).take (u.size.val - 4)) ⦄ := by
    split
    · have lt : file.length < u.size.val - 4 := by scalar_tac
      apply WP.spec_mono (add_to_sum_spec u.sum b _ sum)
      intro r hr
      rw [hr, List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    · have ge : u.size.val - 4 ≤ file.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [sum, List.take_append_of_le_length ge]
  step with new_sum as ⟨ i2, h_i2 ⟩
  step as ⟨ i3, h_i3 ⟩
  have one : i3.val = (file ++ [byte b]).length := by omega
  have most' : (file ++ [byte b]).length ≤ u.size.val := by omega
  -- A part of the file that the new byte is not in.
  have away : ∀ {l : List U8} {p n : Nat}, (∀ i < n, p + i < file.length → (bytes l)[i]? = file[p + i]?) →
      ¬ (p ≤ file.length ∧ file.length < p + n) → ∀ i < n, p + i < (file ++ [byte b]).length →
      (bytes l)[i]? = (file ++ [byte b])[p + i]? := fun old out i lt lt' => by
    rw [old i lt (by omega), List.getElem?_append_left (by omega)]
  have head : ∀ i < 293, 0 + i < file.length → (bytes u.head.val)[i]? = file[0 + i]? := by
    simpa using head
  have now {a : Array U8 293#usize} (h : ∀ i < 293, 0 + i < (file ++ [byte b]).length →
      (bytes a.val)[i]? = (file ++ [byte b])[0 + i]?) :
      ∀ i < 293, i < (file ++ [byte b]).length → (bytes a.val)[i]? = (file ++ [byte b])[i]? := by
    simpa using h
  split
  · have lt : file.length < 293 := by scalar_tac
    step as ⟨ a, h_a ⟩
    have rest := away tail (by omega)
    refine ⟨ ⟨ one, room, most', now ?_, rest, h_i2 ⟩, ?_ ⟩
    · rw [h_a, Array.set_val_eq, h_at]
      exact filled b (by simp) (by omega) lt head
    · rw [if_neg (by omega)]
  · have ge : 293 ≤ file.length := by scalar_tac
    split
    · have lt : file.length < u.size.val - 16 := by scalar_tac
      have rest := away tail (by omega)
      simp only [WP.spec_ok]
      exact ⟨ ⟨ one, room, most', now (away head (by omega)), rest, h_i2 ⟩, rfl,
        by rw [if_pos ⟨ ge, lt ⟩] ⟩
    · have ge' : u.size.val - 16 ≤ file.length := by scalar_tac
      step as ⟨ i4, h_i4, _ ⟩
      step as ⟨ a, h_a ⟩
      refine ⟨ ⟨ one, room, most', now (away head (by omega)), ?_, h_i2 ⟩, ?_ ⟩
      · rw [h_a, Array.set_val_eq, h_i4]
        exact filled b (by simp) (by simp only; omega) (by omega) tail
      · rw [if_neg (by omega)]

/-! ## The end of the file -/

theorem flash_val : core_rs.unwrapping.FLASH.val = flash := by
  unfold core_rs.unwrapping.FLASH; rfl

/-- What an array holds of a file, as a part of the file. -/
theorem part_of {l : List U8} {file : List UInt8} {p n i k : Nat}
    (old : ∀ i < n, p + i < file.length → (bytes l)[i]? = file[p + i]?) (inside : i + k ≤ n)
    (whole : p + n ≤ file.length) : part (bytes l) i k = part file (p + i) k := by
  apply List.ext_getElem?
  intro j
  simp only [part, List.getElem?_take, List.getElem?_drop]
  split
  · rw [old (i + j) (by omega) (by omega), Nat.add_assoc]
  · rfl

/-- Four bytes of an array as a number. The header of an image and the head of a file use the same. -/
theorem four_spec {n : Usize} (a : Array U8 n) (i : Usize) (lt : i.val + 3 < n.val) :
    (do
      let i0 ← Array.index_usize a i
      let i1 ← i + 1#usize
      let i2 ← Array.index_usize a i1
      let i3 ← i + 2#usize
      let i4 ← Array.index_usize a i3
      let i5 ← i + 3#usize
      let i6 ← Array.index_usize a i5
      ok (core.num.U32.from_le_bytes (Array.make 4#usize [i0, i2, i4, i6]))) ⦃ r =>
        r.val = number (bytes a.val) i.val ⦄ := by
  have := n.hBounds
  step as ⟨ i0, h0 ⟩
  step as ⟨ i1, h1 ⟩
  step as ⟨ i2, h2 ⟩
  step as ⟨ i3, h3 ⟩
  step as ⟨ i4, h4 ⟩
  step as ⟨ i5, h5 ⟩
  step as ⟨ i6, h6 ⟩
  rw [number_of_four rfl, number, part_four _ _ (by simp; omega), h0, h2, h4, h6]
  simp only [h1, h3, h5]

@[step]
theorem head_number_spec (u : Unwrapper) (i : Usize) (lt : i.val + 3 < 293) :
    Unwrapper.number u i ⦃ r => r.val = number (bytes u.head.val) i.val ⦄ :=
  four_spec u.head i lt

/-- One of several conditions, all of which must hold. -/
theorem both {c P Q : Prop} [Decidable c] {rest : Result Bool} (h : c ↔ P)
    (then_ : rest ⦃ r => r = true ↔ Q ⦄) :
    (if c then rest else ok false) ⦃ r => r = true ↔ P ∧ Q ⦄ := by
  split
  · rename_i yes
    exact WP.spec_mono then_ fun r hr => by rw [hr, and_iff_right (h.mp yes)]
  · rename_i no
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    exact fun yes => absurd (h.mpr yes) no

theorem bytes_slice (l : List U8) (a b : Nat) : bytes (List.slice a b l) = part (bytes l) a (b - a) := by
  simp [bytes, List.slice, part, List.map_take, List.map_drop]

theorem part_one (l : List U8) (i : Nat) (h : i < l.length) : part (bytes l) i 1 = [byte l[i]] := by
  apply List.ext_getElem?
  intro j
  rcases j with _ | j
  · simp [part, bytes, h]
  · simp [part]

theorem byte_eq (a b : U8) : byte a = byte b ↔ a = b := by
  simpa [bytes] using bytes_injective (a := [a]) (b := [b])

theorem fits_spec (u : Unwrapper) (room : around ≤ u.size.val) :
    Unwrapper.fits u ⦃ r => r = true ↔
      part (bytes u.head.val) 0 6 = [0x44, 0x66, 0x75, 0x53, 0x65, 1] ∧
      number (bytes u.head.val) 6 = u.size.val - 16 ∧ part (bytes u.head.val) 10 1 = [1] ∧
      part (bytes u.head.val) 11 6 = [0x54, 0x61, 0x72, 0x67, 0x65, 0x74] ∧
      number (bytes u.head.val) 277 = u.size.val - 16 - 285 ∧ number (bytes u.head.val) 281 = 1 ∧
      number (bytes u.head.val) 289 = u.size.val - 16 - 293 ∧
      part (bytes u.tail.val) 6 6 = [0x1A, 0x01, 0x55, 0x46, 0x44, 16] ⦄ := by
  simp only [around] at room
  have hh := head_val
  have ht := tail_val
  unfold Unwrapper.fits core_rs.unwrapping.is
  step as ⟨ i, h_i ⟩
  have h_i : i.val = 16 := by rw [h_i, UScalar.cast_val_eq, ht]; rfl
  step as ⟨ before, h_before, _ ⟩
  have text {a : Slice U8} {n : Usize} {l : Array U8 n} {e x : List UInt8} {i k : Nat}
      (h : a.val = List.slice i k l.to_slice.val) (he : e = x) :
      bytes a.val = e ↔ part (bytes l.val) i (k - i) = x := by
    rw [h, bytes_slice, he, Array.val_to_slice]
  have same (n m : U32) (x : Nat) (h : m.val = x) : n = m ↔ n.val = x := by
    rw [← h]; exact UScalar.eq_equiv n m
  step as ⟨ s, h_s ⟩
  step as ⟨ s1, h_s1 ⟩
  step as ⟨ b, h_b ⟩
  refine both (by refine h_b.trans (text h_s ?_); rw [h_s1]; decide) ?_
  step as ⟨ n1, h_n1 ⟩
  refine both (by rw [same _ _ _ h_before, h_n1, h_i]) ?_
  step as ⟨ x, h_x ⟩
  refine both (by rw [part_one _ _ (by simp)]; rw [h_x, ← byte_eq]; simp; rfl) ?_
  step as ⟨ s2, h_s2 ⟩
  step as ⟨ s3, h_s3 ⟩
  step as ⟨ b1, h_b1 ⟩
  refine both (by refine h_b1.trans (text h_s2 ?_); rw [h_s3]; decide) ?_
  step as ⟨ i3, h_i3 ⟩
  step as ⟨ i4, h_i4, _ ⟩
  refine both (by rw [same _ _ _ h_i4, h_i3, h_before, h_i]) ?_
  step as ⟨ i5, h_i5 ⟩
  refine both (by rw [same _ _ 1 rfl, h_i5]) ?_
  step as ⟨ i6, h_i6 ⟩
  step as ⟨ i7, h_i7 ⟩
  have h_i7 : i7.val = 293 := by rw [h_i7, UScalar.cast_val_eq, hh]; rfl
  step as ⟨ i8, h_i8, _ ⟩
  refine both (by rw [same _ _ _ h_i8, h_i6, h_before, h_i, h_i7]) ?_
  step as ⟨ s4, h_s4 ⟩
  step as ⟨ s5, h_s5 ⟩
  step as ⟨ b2, h_b2 ⟩
  refine h_b2.trans (text h_s4 ?_)
  rw [h_s5]
  decide

/-- The image that a whole file has. -/
def contained (file : List UInt8) : List UInt8 := part file 293 (file.length - around)

theorem file_end_spec (u : Unwrapper) (file : List UInt8) (h : Took u file) :
    Unwrapper.finish u ⦃ r => r = .Ok () ↔
      file.length = u.size.val ∧ Holds file (contained file) ⦄ := by
  have room := h.room
  unfold Unwrapper.finish
  split
  · rename_i ne
    have ne : u.taken.val ≠ u.size.val := by simpa using ne
    simp only [WP.spec_ok, reduceCtorEq, false_iff, not_and]
    exact fun e => absurd (h.taken.trans e) ne
  · rename_i eq
    have eq : u.taken.val = u.size.val := by simpa using eq
    have full : file.length = u.size.val := h.taken.symm.trans eq
    simp only [around] at room
    have inside : (contained file).length = file.length - 309 := by
      rw [contained, part_length _ _ _ (by simp [around]; omega)]; rfl
    have last : file.length - 16 + 6 = file.length - 10 := by omega
    have hd (i k : Nat) (le : i + k ≤ 293) : part (bytes u.head.val) i k = part file i k := by
      rw [part_of (p := 0) (n := 293) (by simpa using h.head) le (by omega), Nat.zero_add]
    have tl (i k : Nat) (le : i + k ≤ 16) :
        part (bytes u.tail.val) i k = part file (file.length - 16 + i) k := by
      rw [part_of (p := u.size.val - 16) (n := 16) h.tail le (by omega), full]
    have hdn (i : Nat) (le : i + 4 ≤ 293) : number (bytes u.head.val) i = number file i := by
      rw [number, number, hd _ _ le]
    step with fits_spec u h.room as ⟨ fit, h_fit ⟩
    rw [hd _ _ (by omega), hd _ _ (by omega), hd _ _ (by omega), hdn _ (by omega),
      hdn _ (by omega), hdn _ (by omega), hdn _ (by omega), tl _ _ (by omega)] at h_fit
    split
    · rename_i yes
      obtain ⟨ h1, h2, h3, h4, h5, h6, h7, h8 ⟩ := h_fit.mp yes
      step as ⟨ place, h_place ⟩
      rw [hdn _ (by omega)] at h_place
      split
      · rename_i ne
        have ne : place.val ≠ flash := by simpa [flash_val] using ne
        simp only [WP.spec_ok, reduceCtorEq, false_iff, not_and]
        exact fun _ holds => ne (h_place.trans holds.place)
      · rename_i eq
        have eq : place.val = flash := by simpa [flash_val] using eq
        step as ⟨ a, ha ⟩
        step as ⟨ b, hb ⟩
        step as ⟨ c, hc ⟩
        step as ⟨ d, hd' ⟩
        step as ⟨ y, hy ⟩
        have h_y : y.val = number file (file.length - 4) := by
          rw [number_of_four hy, number, show file.length - 4 = file.length - 16 + 12 by omega,
            ← tl _ _ (by omega), part_four _ _ (by simp), ha, hb, hc, hd']
        have h_sum : u.sum.val = (crc (file.take (file.length - 4))).toNat := by
          rw [full, ← h.sum]; rfl
        split
        · rename_i ne
          have ne : y.val ≠ u.sum.val := by simpa using ne
          simp only [WP.spec_ok, reduceCtorEq, false_iff, not_and]
          exact fun _ holds => ne (by rw [h_y, h_sum, holds.sum])
        · rename_i same
          have same : y.val = u.sum.val := by simpa using same
          simp only [WP.spec_ok, true_iff]
          exact ⟨ full, {
            size := by rw [inside]; simp only [around]; omega
            inside := by rw [inside]; rfl
            signature := h1
            file_size := by rw [h2, full]
            targets := h3
            target := h4
            target_size := by rw [h5, inside]; omega
            elements := h6
            place := by rw [← h_place, eq]
            element_size := by rw [h7, inside]; omega
            ending := by rw [← h8, last]
            sum := by rw [← h_y, same, h_sum] } ⟩
    · rename_i no
      simp only [WP.spec_ok, reduceCtorEq, false_iff, not_and]
      intro _ holds
      refine no (h_fit.mpr ⟨ holds.signature, ?_, holds.targets, holds.target, ?_, holds.elements,
        ?_, ?_ ⟩)
      · rw [holds.file_size, full]
      · rw [holds.target_size, inside]; omega
      · rw [holds.element_size, inside]; omega
      · rw [last, holds.ending]

/-- A file holds at most one image, and it is this part of the file. -/
theorem holds_contained {file image : List UInt8} (h : Holds file image) : image = contained file := by
  rw [contained, h.size, Nat.add_sub_cancel, h.inside]

end Proofs
