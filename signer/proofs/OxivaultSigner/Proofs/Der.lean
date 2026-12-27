import OxivaultSigner.Generated.Review
import OxivaultSigner.Meaning.Review
import OxivaultSigner.Proofs.Address
import OxivaultSigner.Proofs.Derive

/-! # Signatures in DER -/

open Aeneas Aeneas.Std Result
open Spec (shortest derInteger der)

namespace Proofs.Der

theorem shortest_length (l : List UInt8) : (shortest l).length ≤ l.length ∧
    (l ≠ [] → 1 ≤ (shortest l).length) := by
  fun_induction shortest l with
  | case1 b rest small ih => simp only [List.length_cons] at ih ⊢; exact ⟨ by omega, fun _ => ih.2 (by simp) ⟩
  | case2 b rest large => simp
  | case3 l _ => exact ⟨ le_refl _, List.length_pos_iff.mpr ⟩

@[step]
theorem needless_loop_spec (number : Array U8 33#usize) (i : Usize) (small : i.val ≤ 32) :
    core_rs.signing.needless_loop number i ⦃ r => r.val ≤ 32 ∧
      Meaning.bytes (number.val.drop r.val) = shortest (Meaning.bytes (number.val.drop i.val)) ⦄ := by
  have len : number.val.length = 33 := by simp
  unfold core_rs.signing.needless_loop
  split
  · rename_i lt
    have lt : i.val < 32 := by scalar_tac
    have cut : number.val.drop i.val = number.val[i.val] :: number.val[i.val + 1] ::
        number.val.drop (i.val + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    step as ⟨ b, hb ⟩
    have hb : b = number.val[i.val] := by simpa using hb
    split
    · rename_i zero
      step as ⟨ i2, hi ⟩
      step as ⟨ b2, hb2 ⟩
      have hb2 : b2 = number.val[i.val + 1] := by simpa [hi] using hb2
      have first : Meaning.byte number.val[i.val] = 0 := by rw [← hb, zero]; rfl
      split
      · rename_i low
        apply WP.spec_mono (needless_loop_spec number i2 (by omega))
        rintro r ⟨ h1, h2 ⟩
        refine ⟨ h1, h2.trans ?_ ⟩
        have low : Meaning.byte number.val[i.val + 1] < 0x80 := by
          rw [← hb2]; exact low
        rw [cut, hi, List.drop_eq_getElem_cons (by omega)]
        simp only [Meaning.bytes, List.map_cons, first]
        rw [shortest, ite_eq_left low]
      · rename_i high
        have high : ¬ Meaning.byte number.val[i.val + 1] < 0x80 := by
          rw [← hb2]; exact high
        simp only [WP.spec_ok]
        refine ⟨ small, ?_ ⟩
        rw [cut]
        simp only [Meaning.bytes, List.map_cons, first]
        rw [shortest, ite_eq_right high]
    · rename_i more
      simp only [WP.spec_ok]
      refine ⟨ small, ?_ ⟩
      rw [cut]
      have : Meaning.byte number.val[i.val] ≠ 0 := by
        rw [← hb]
        exact fun e => more ((byte_is b 0#u8).mp e)
      simp only [Meaning.bytes, List.map_cons]
      rw [shortest]
      rintro b' rest e
      exact this (List.cons.inj e).1
  · rename_i ge
    have : i.val = 32 := by scalar_tac
    simp only [WP.spec_ok, this, le_refl, true_and]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [Meaning.bytes, shortest]
termination_by 32 - i.val
decreasing_by scalar_tac

theorem put {α : Type} (l c : List α) (k : Nat) (a b : α) (room : k + 2 + c.length ≤ l.length) :
    (((l.set k a).set (k + 1) b).setSlice! (k + 2) c).take (k + 2 + c.length) =
      l.take k ++ a :: b :: c := by
  have front : ((l.set k a).set (k + 1) b).take (k + 2) = l.take k ++ [a, b] := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp only [List.length_take, List.length_set] at h1
      have cut : (l.take k).length = k := by simp; omega
      simp only [List.getElem_take, List.getElem_set, List.getElem_append, cut]
      rcases (by omega : i < k ∨ i = k ∨ i = k + 1) with lt | rfl | rfl
      · simp [lt, Nat.ne_of_gt lt, Nat.ne_of_gt (Nat.lt_succ_of_lt lt)]
      · simp
      · simp
  simp only [List.setSlice!, List.length_set]
  rw [Nat.min_eq_left (by omega), List.take_length, front, List.take_append_of_le_length (by simp; omega),
    List.take_of_length_le (by simp; omega)]
  simp

theorem length_byte (n : Usize) : Meaning.byte (UScalar.cast .U8 n) = UInt8.ofNat n.val := by
  apply UInt8.toNat_inj.mp
  rw [byte_toNat, UScalar.cast_val_eq, UInt8.toNat_ofNat']
  rfl

theorem derInteger_length (n : List UInt8) :
    3 ≤ (derInteger n).length ∧ (derInteger n).length ≤ n.length + 3 := by
  have ⟨ h1, h2 ⟩ := shortest_length (0x00 :: n)
  have h2 := h2 (by simp)
  simp only [derInteger, List.length_cons] at h1 ⊢
  omega

theorem der_length (signature : List UInt8) (h : signature.length = 64) :
    (der signature).length ≤ 72 := by
  have h1 := (derInteger_length (signature.take 32)).2
  have h2 := (derInteger_length (signature.drop 32)).2
  simp only [List.length_take, List.length_drop, h] at h1 h2
  simp only [der, List.length_cons, List.length_append]
  omega

@[step]
theorem put_integer_spec (memory : Array U8 72#usize) (start : Usize) (number : Array U8 33#usize)
    (n : List UInt8) (h : Meaning.bytes number.val = 0x00 :: n) (room : start.val ≤ 37) :
    core_rs.signing.put_integer memory start number ⦃ e memory' =>
      e.val = start.val + (derInteger n).length ∧
      Meaning.bytes (memory'.val.take e.val) =
        Meaning.bytes (memory.val.take start.val) ++ derInteger n ⦄ := by
  have len : number.val.length = 33 := by simp
  have len' : memory.val.length = 72 := by simp
  unfold core_rs.signing.put_integer
  simp only [core_rs.signing.needless]
  step as ⟨ skip, h1, h2 ⟩
  have content : (shortest (0x00 :: n)).length = 33 - skip.val := by
    have := congrArg List.length h2
    simp only [Meaning.bytes, List.length_map, List.length_drop, len] at this
    rw [this, ← h]; simp [Meaning.bytes]
  step as ⟨ i, hi ⟩
  step as ⟨ i1, hi1 ⟩
  step as ⟨ e, he ⟩
  step as ⟨ m1, hm1 ⟩
  step as ⟨ i2, hi2 ⟩
  step as ⟨ i3, hi3 ⟩
  step as ⟨ m2, hm2 ⟩
  step as ⟨ s, back, hs, hs', hback ⟩
  step as ⟨ s1, hs1 ⟩
  have s1_length : s1.val.length = 33 - skip.val := by simp [hs1, len]
  rw [Derive.copy_whole _ _ _ (by rw [hs, s1_length]; simp [List.slice, len']; omega)]
  simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair, derInteger, List.length_cons, content]
  refine ⟨ by omega, ?_ ⟩
  have at_i : i2.val = start.val + 1 := hi2
  have at_e : e.val = start.val + 2 + s1.val.length := by omega
  rw [hback, hm2, hm1, Array.set_val_eq, Array.set_val_eq, at_i, hi, at_e, put _ _ _ _ _ (by omega)]
  simp only [Meaning.bytes, List.map_append, List.map_cons, hi3, length_byte, hi1]
  congr 3
  rw [List.drop_zero] at h2
  rw [h] at h2
  rw [← h2, hs1, Array.val_to_slice]
  rfl

theorem encode_spec (signature : Array U8 64#usize) :
    core_rs.signing.encode signature ⦃ s =>
      Meaning.signature s = der (Meaning.bytes signature.val) ∧
        8 ≤ s.length.val ∧ s.length.val ≤ 72 ⦄ := by
  have len : signature.val.length = 64 := by simp
  unfold core_rs.signing.encode
  step with Derive.halves_spec signature as ⟨ r, s, hr, hs ⟩
  have r_length : (Meaning.bytes r.val).length = 32 := by simp [Meaning.bytes]
  have s_length : (Meaning.bytes s.val).length = 32 := by simp [Meaning.bytes]
  step with Derive.zero_first_spec r as ⟨ a, ha ⟩
  rw [Meaning.number, Derive.bigEndian_of _ _ r_length, hr] at ha
  have r_small := derInteger_length ((Meaning.bytes signature.val).take 32)
  have s_small := derInteger_length ((Meaning.bytes signature.val).drop 32)
  rw [← hr, r_length] at r_small
  rw [← hs, s_length] at s_small
  rw [hr] at r_small
  rw [hs] at s_small
  step as ⟨ middle, d1, h1, h2 ⟩
  step with Derive.zero_first_spec s as ⟨ b, hb ⟩
  rw [Meaning.number, Derive.bigEndian_of _ _ s_length, hs] at hb
  step as ⟨ e, d2, h3, h4 ⟩
  step as ⟨ d3, h5 ⟩
  step as ⟨ i, h6 ⟩
  simp only [lift, Std.bind_ok]
  step as ⟨ d4, h7 ⟩
  refine ⟨ ?_, by omega, by omega ⟩
  have d2_length : d2.val.length = 72 := by simp
  have content : ((d2.val.take e.val).map Meaning.byte).drop 2 =
      derInteger ((Meaning.bytes signature.val).take 32) ++
        derInteger ((Meaning.bytes signature.val).drop 32) := by
    have h4 := congrArg (List.drop 2) h4
    rw [h2, List.append_assoc, List.drop_append_of_le_length (by simp [Meaning.bytes])] at h4
    refine h4.trans ?_
    rw [List.drop_eq_nil_of_le (by simp [Meaning.bytes]), List.nil_append]
  have cut : ((d2.val.set 0 48#u8).set 1 (UScalar.cast .U8 i)).take e.val =
      48#u8 :: UScalar.cast .U8 i :: (d2.val.take e.val).drop 2 := by
    obtain ⟨ x, y, rest, eq ⟩ : ∃ x y rest, d2.val = x :: y :: rest := by
      match h : d2.val, d2_length with
      | x :: y :: rest, _ => exact ⟨ x, y, rest, rfl ⟩
    obtain ⟨ n, hn ⟩ : ∃ n, e.val = n + 2 := ⟨ e.val - 2, by omega ⟩
    simp [eq, hn]
  simp only [Meaning.signature, der, h7, h5, Array.set_val_eq]
  refine (congrArg Meaning.bytes cut).trans ?_
  simp only [Meaning.bytes, List.map_cons, List.map_drop]
  simp only [Meaning.bytes] at content
  rw [content, length_byte, h6, h3, h1]
  rw [Nat.add_assoc, Nat.add_sub_cancel_left, List.length_append]
  rfl

end Proofs.Der
