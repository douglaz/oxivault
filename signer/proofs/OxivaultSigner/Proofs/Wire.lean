import OxivaultSigner.Generated.File
import OxivaultSigner.Proofs.Basic
import OxivaultSigner.Proofs.Format

/-!
# The reader

Every reading function either returns a value whose encoding is exactly the bytes it used up, or
refuses, and then the bytes do not start with the encoding of any allowed value.
-/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader)

namespace Proofs

open Spec

/-- The bytes a reader still has. -/
def left (r : wire.Reader) : List UInt8 := Meaning.bytes r.rest.val

/-- What a reading function promises. `mean` says what the Rust value stands for. -/
def Reads {α β : Type} (good : α → Prop) (write : α → List UInt8) (mean : β → α)
    (before : wire.Reader) (r : core.result.Result β refusal.Refusal) (after : wire.Reader) :
    Prop :=
  match r with
  | .Ok v => good (mean v) ∧ left before = write (mean v) ++ left after
  | .Err _ => ∀ a tail, good a → left before ≠ write a ++ tail

/-- `usize` has 32 or 64 bits, so it always fits. -/
theorem usize_fits_u64 (n : Usize) : n.val ≤ UScalar.max .U64 := by
  have h : n.val < 2 ^ System.Platform.numBits := n.bv.isLt
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [U64.max_eq]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] at h <;> omega

/-- Reads exactly the number of bytes asked for. -/
@[step]
theorem take_spec (self : wire.Reader) (count : U64) :
    core_rs.wire.Reader.take self count ⦃ r after =>
      Reads (·.length = count.val) id (fun s : Slice U8 => Meaning.bytes s.val) self r after ⦄ := by
  unfold core_rs.wire.Reader.take
  step with UScalar.cast_inBounds_spec as ⟨ size, h_size ⟩
  · exact usize_fits_u64 _
  split
  · rename_i h
    simp only [WP.spec_ok, WP.uncurry'_pair, Reads, id]
    intro a tail ha e
    have := congrArg List.length e
    simp only [left, bytes_length, List.length_append] at this
    scalar_tac
  · rename_i h
    step with UScalar.cast_inBounds_spec as ⟨ n, h_n ⟩
    step as ⟨ taken, rest, h1, h2, h3, h4 ⟩
    simp only [Reads, id, left, h3, h4, Meaning.bytes, ← List.map_append,
      List.take_append_drop, and_true]
    scalar_tac

/-- Turns "refused after `take`" into "no such number is there". -/
theorem no_number {count : Nat} {l : List UInt8}
    (h : ∀ (a tail : List UInt8), a.length = count → l ≠ a ++ tail) (n : Nat) (tail : List UInt8) :
    l ≠ littleEndian count n ++ tail :=
  h _ _ (by simp)

@[step]
theorem u8_spec (self : wire.Reader) :
    core_rs.wire.Reader.u8 self ⦃ r after =>
      Reads (· < 256) (littleEndian 1) (·.val) self r after ⦄ := by
  unfold core_rs.wire.Reader.u8
  step as ⟨ r, after, h ⟩
  rcases r with v | e
  · question_mark
    obtain ⟨ h_len, h ⟩ := h
    simp only [bytes_length] at h_len
    step as ⟨ b, h_b ⟩
    obtain ⟨ x, hv ⟩ := List.length_eq_one_iff.mp h_len
    refine ⟨ by scalar_tac, ?_ ⟩
    have := (fromLE_toNat [x.bv]).1
    simp_all [Meaning.bytes, Meaning.byte, BitVec.fromLEBytes, littleEndian]
  · question_mark
    exact fun n tail _ => no_number h n tail

/-- Bytes read as a number, lowest first, are that number's encoding. -/
theorem le_bytes {ty : UScalarTy} {v w : List U8} {y : UScalar ty}
    {e : 8 * (w.map U8.bv).length = ty.numBits}
    (h : y.bv = (BitVec.fromLEBytes (w.map U8.bv)).cast e) (hw : w = v) :
    Meaning.bytes v = littleEndian v.length y.val := by
  subst hw
  have := (fromLE_toNat (w.map U8.bv)).1
  simp only [List.length_map, List.map_map] at this
  rw [← UScalar.bv_toNat, h, BitVec.toNat_cast, this]
  rfl

@[step]
theorem u16_spec (self : wire.Reader) :
    core_rs.wire.Reader.u16 self ⦃ r after =>
      Reads (· < 2 ^ 16) (littleEndian 2) (·.val) self r after ⦄ := by
  unfold core_rs.wire.Reader.u16
  step as ⟨ r, after, h ⟩
  rcases r with v | e
  · question_mark
    obtain ⟨ h_len, h ⟩ := h
    simp only [bytes_length] at h_len
    match hv : v.val, h_len with
    | [a, b], _ =>
      step*
      refine ⟨ by scalar_tac, ?_ ⟩
      simp only [id] at h
      rw [h, le_bytes i2_post (v := v.val) (by simp [Array.make, *]), hv]
      rfl
  · question_mark
    exact fun n tail _ => no_number h n tail

@[step]
theorem u32_spec (self : wire.Reader) :
    core_rs.wire.Reader.u32 self ⦃ r after =>
      Reads (· < 2 ^ 32) (littleEndian 4) (·.val) self r after ⦄ := by
  unfold core_rs.wire.Reader.u32
  step as ⟨ r, after, h ⟩
  rcases r with v | e
  · question_mark
    obtain ⟨ h_len, h ⟩ := h
    simp only [bytes_length] at h_len
    match hv : v.val, h_len with
    | [a, b, c, d], _ =>
      step*
      refine ⟨ by scalar_tac, ?_ ⟩
      simp only [id] at h
      rw [h, le_bytes i4_post (v := v.val) (by simp [Array.make, *]), hv]
      rfl
  · question_mark
    exact fun n tail _ => no_number h n tail

@[step]
theorem u64_spec (self : wire.Reader) :
    core_rs.wire.Reader.u64 self ⦃ r after =>
      Reads (· < 2 ^ 64) (littleEndian 8) (·.val) self r after ⦄ := by
  unfold core_rs.wire.Reader.u64
  step as ⟨ r, after, h ⟩
  rcases r with v | e
  · question_mark
    obtain ⟨ h_len, h ⟩ := h
    simp only [bytes_length] at h_len
    match hv : v.val, h_len with
    | [a, b, c, d, e, f, g, i], _ =>
      step*
      refine ⟨ by scalar_tac, ?_ ⟩
      simp only [id] at h
      rw [h, le_bytes i8_post (v := v.val) (by simp [Array.make, *]), hv]
      rfl
  · question_mark
    exact fun n tail _ => no_number h n tail

/-- The first byte of a CompactSize decides which of the four forms it has. -/
theorem compactSize_forms (n : Nat) (hn : n < 2 ^ 64) :
    (n < 0xfd ∧ compactSize n = [UInt8.ofNat n]) ∨
    (0xfd ≤ n ∧ n < 2 ^ 16 ∧ compactSize n = 0xfd :: littleEndian 2 n) ∨
    (2 ^ 16 ≤ n ∧ n < 2 ^ 32 ∧ compactSize n = 0xfe :: littleEndian 4 n) ∨
    (2 ^ 32 ≤ n ∧ compactSize n = 0xff :: littleEndian 8 n) := by
  unfold compactSize
  split_ifs with h1 h2 h3
  · exact .inl ⟨ h1, by simp [littleEndian, Nat.mod_eq_of_lt (show n < 256 by omega)] ⟩
  · exact .inr (.inl ⟨ by omega, h2, rfl ⟩)
  · exact .inr (.inr (.inl ⟨ by omega, h3, rfl ⟩))
  · exact .inr (.inr (.inr ⟨ by omega, rfl ⟩))

/-! If the first byte announces a form, only a number of that form can be there. -/

theorem form_fd {l mid tail : List UInt8} {n : Nat} (hl : l = 0xfd :: mid) (hn : n < 2 ^ 64)
    (e : l = compactSize n ++ tail) :
    0xfd ≤ n ∧ n < 2 ^ 16 ∧ mid = littleEndian 2 n ++ tail := by
  subst hl
  rcases compactSize_forms n hn with ⟨ h, f ⟩ | ⟨ h, h', f ⟩ | ⟨ h, h', f ⟩ | ⟨ h, f ⟩ <;>
    rw [f] at e <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  all_goals first
    | exact ⟨ by omega, by omega, e.2 ⟩
    | exact absurd e.1 (by decide)
    | exact absurd (byte_inj (a := 0xfd) (by decide) (by omega) e.1) (by omega)

theorem form_fe {l mid tail : List UInt8} {n : Nat} (hl : l = 0xfe :: mid) (hn : n < 2 ^ 64)
    (e : l = compactSize n ++ tail) :
    2 ^ 16 ≤ n ∧ n < 2 ^ 32 ∧ mid = littleEndian 4 n ++ tail := by
  subst hl
  rcases compactSize_forms n hn with ⟨ h, f ⟩ | ⟨ h, h', f ⟩ | ⟨ h, h', f ⟩ | ⟨ h, f ⟩ <;>
    rw [f] at e <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  all_goals first
    | exact ⟨ by omega, by omega, e.2 ⟩
    | exact absurd e.1 (by decide)
    | exact absurd (byte_inj (a := 0xfe) (by decide) (by omega) e.1) (by omega)

theorem form_ff {l mid tail : List UInt8} {n : Nat} (hl : l = 0xff :: mid) (hn : n < 2 ^ 64)
    (e : l = compactSize n ++ tail) :
    2 ^ 32 ≤ n ∧ n < 2 ^ 64 ∧ mid = littleEndian 8 n ++ tail := by
  subst hl
  rcases compactSize_forms n hn with ⟨ h, f ⟩ | ⟨ h, h', f ⟩ | ⟨ h, h', f ⟩ | ⟨ h, f ⟩ <;>
    rw [f] at e <;> simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  all_goals first
    | exact ⟨ by omega, by omega, e.2 ⟩
    | exact absurd e.1 (by decide)
    | exact absurd (byte_inj (a := 0xff) (by decide) (by omega) e.1) (by omega)

@[step]
theorem compact_size_spec (self : wire.Reader) :
    core_rs.wire.Reader.compact_size self ⦃ r after =>
      Reads (· < 2 ^ 64) compactSize (·.val) self r after ⦄ := by
  unfold core_rs.wire.Reader.compact_size
  step as ⟨ r, mid, h ⟩
  rcases r with first | e
  · question_mark
    obtain ⟨ h_first, h ⟩ := h
    split
    · replace h : left self = 0xff :: left mid := h
      step as ⟨ r, after, h' ⟩
      rcases r with value | e
      · question_mark
        obtain ⟨ hv, h' ⟩ := h'
        split
        · question_mark
          intro n tail hn e
          obtain ⟨ h1, h2, e ⟩ := form_ff h hn e
          have := (unique_littleEndian 8 _ _ _ _ hv h2 (h'.symm.trans e)).1
          scalar_tac
        · question_mark
          refine ⟨ hv, ?_ ⟩
          rcases compactSize_forms value.val hv with f | f | f | f
          all_goals first
            | (exfalso; scalar_tac)
            | simp only [h, h', f.2, List.cons_append]
      · question_mark
        intro n tail hn e
        obtain ⟨ h1, h2, e ⟩ := form_ff h hn e
        exact h' n tail h2 e
    · replace h : left self = 0xfe :: left mid := h
      step as ⟨ r, after, h' ⟩
      rcases r with value | e
      · question_mark
        obtain ⟨ hv, h' ⟩ := h'
        step as ⟨ wide, h_wide ⟩
        split
        · question_mark
          intro n tail hn e
          obtain ⟨ h1, h2, e ⟩ := form_fe h hn e
          have := (unique_littleEndian 4 _ _ _ _ hv h2 (h'.symm.trans e)).1
          scalar_tac
        · question_mark
          have hw : wide.val = value.val := by scalar_tac
          refine ⟨ by scalar_tac, ?_ ⟩
          simp only [hw]
          rcases compactSize_forms value.val (by scalar_tac) with f | f | f | f
          all_goals first
            | (exfalso; scalar_tac)
            | simp only [h, h', f.2.2, List.cons_append]
      · question_mark
        intro n tail hn e
        obtain ⟨ h1, h2, e ⟩ := form_fe h hn e
        exact h' n tail h2 e
    · replace h : left self = 0xfd :: left mid := h
      step as ⟨ r, after, h' ⟩
      rcases r with value | e
      · question_mark
        obtain ⟨ hv, h' ⟩ := h'
        step as ⟨ wide, h_wide ⟩
        split
        · question_mark
          intro n tail hn e
          obtain ⟨ h1, h2, e ⟩ := form_fd h hn e
          have := (unique_littleEndian 2 _ _ _ _ hv h2 (h'.symm.trans e)).1
          scalar_tac
        · question_mark
          have hw : wide.val = value.val := by scalar_tac
          refine ⟨ by scalar_tac, ?_ ⟩
          simp only [hw]
          rcases compactSize_forms value.val (by scalar_tac) with f | f | f | f
          all_goals first
            | (exfalso; scalar_tac)
            | simp only [h, h', f.2.2, List.cons_append]
      · question_mark
        intro n tail hn e
        obtain ⟨ h1, h2, e ⟩ := form_fd h hn e
        exact h' n tail h2 e
    · rename_i n1 n2 n3
      step as ⟨ wide, h_wide ⟩
      have hw : wide.val = first.val := by scalar_tac
      have small : first.val < 0xfd := by
        have h1 : first.val ≠ 255 := fun e => n1 (UScalar.eq_of_val_eq e)
        have h2 : first.val ≠ 254 := fun e => n2 (UScalar.eq_of_val_eq e)
        have h3 : first.val ≠ 253 := fun e => n3 (UScalar.eq_of_val_eq e)
        scalar_tac
      split
      · exfalso; scalar_tac
      · question_mark
        refine ⟨ by scalar_tac, ?_ ⟩
        simp only [h, hw, compactSize, small, ite_true]
  · question_mark
    intro n tail hn e
    rcases compactSize_forms n hn with f | f | f | f
    · exact h n tail (by omega) (by rw [e, f.2]; simp [littleEndian, Nat.mod_eq_of_lt (show n < 256 by omega)])
    · exact h 0xfd _ (by decide) (by rw [e, f.2.2]; rfl)
    · exact h 0xfe _ (by decide) (by rw [e, f.2.2]; rfl)
    · exact h 0xff _ (by decide) (by rw [e, f.2]; rfl)

/-- A script: its length, then its bytes. -/
@[step]
theorem script_spec (self : wire.Reader) :
    core_rs.wire.Reader.script self ⦃ r after =>
      Reads (·.length < 2 ^ 64) scriptBytes (fun s : Slice U8 => Meaning.bytes s.val)
        self r after ⦄ := by
  unfold core_rs.wire.Reader.script
  step as ⟨ r, mid, h ⟩
  rcases r with length | e
  · question_mark
    obtain ⟨ hn, h ⟩ := h
    step as ⟨ r, after, h' ⟩
    rcases r with script | e
    · obtain ⟨ hl, h' ⟩ := h'
      refine ⟨ by simp_all, ?_ ⟩
      simp only [id] at h'
      rw [h, h', scriptBytes, hl, List.append_assoc]
    · intro s tail hs e
      rw [scriptBytes, List.append_assoc] at e
      obtain ⟨ h1, e ⟩ := unique_compactSize _ _ _ _ hn hs (h.symm.trans e)
      exact h' s tail h1.symm e
  · question_mark
    intro s tail hs e
    rw [scriptBytes, List.append_assoc] at e
    exact h s.length _ hs e

@[step]
theorem txid_spec (self : wire.Reader) :
    core_rs.wire.Reader.txid self ⦃ r after =>
      Reads (·.length = 32) id (fun t : Array U8 32#usize => Meaning.bytes t.val) self r after ⦄ := by
  unfold core_rs.wire.Reader.txid
  step as ⟨ s, back, hs, hb ⟩
  step as ⟨ r, after, h ⟩
  rcases r with v | e
  · question_mark
    obtain ⟨ h_len, h ⟩ := h
    simp only [bytes_length] at h_len
    have : s.len = v.len := by scalar_tac
    simp only [core.slice.Slice.copy_from_slice, this, ite_true, Std.bind_ok, WP.spec_ok, WP.uncurry'_pair, hb]
    have e : (Array.from_slice (Array.repeat 32#usize 0#u8) v).val = v.val := by
      simp [Array.from_slice, h_len]
    refine ⟨ by simp [bytes_length], ?_ ⟩
    simp only [e, h]
  · question_mark
    exact h

/-- Accepts exactly the end of the bytes. -/
@[step]
theorem finish_spec (self : wire.Reader) :
    core_rs.wire.Reader.finish self ⦃ r =>
      match r with
      | .Ok _ => left self = []
      | .Err _ => left self ≠ [] ⦄ := by
  unfold core_rs.wire.Reader.finish
  step as ⟨ empty, h ⟩
  split <;> simp_all [left, Meaning.bytes]

@[step]
theorem new_spec (bytes : Slice U8) :
    core_rs.wire.Reader.new bytes ⦃ r => left r = Meaning.bytes bytes.val ⦄ := by
  simp [core_rs.wire.Reader.new, left]

end Proofs
