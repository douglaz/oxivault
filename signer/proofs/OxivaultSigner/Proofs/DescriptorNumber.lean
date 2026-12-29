
import OxivaultSigner.Proofs.Shared

/-! # Decimal descriptor numbers stop at the first non-digit -/

open Aeneas Aeneas.Std Result core_rs
open core.result.Result (Ok Err)
open Spec.Shared Meaning

namespace Proofs.Shared

def decimalDigit (b : UInt8) : Bool := decide (48 ≤ b.toNat ∧ b.toNat ≤ 57)

private def value (n : Nat) (xs : List UInt8) : Nat :=
  xs.foldl (fun acc b => 10 * acc + (b.toNat - 48)) n

private theorem grows (n : Nat) (xs : List UInt8) : n ≤ value n xs := by
  induction xs generalizing n with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    have h := ih (10*n + (b.toNat - 48))
    simp only [value, List.foldl_cons] at *
    omega

private def Scanned (start pos n : Nat) (ds : List UInt8) :
    core.result.Result (U32 × Usize) refusal.Refusal → Prop
  | Ok (m, j) => m.val = value n ds ∧ m.val < 2^31 ∧ j.val = pos + ds.length ∧ start < j.val
  | Err _ => start = pos + ds.length ∨ 2^31 ≤ value n ds

private theorem stop (start pos : Usize) (n : U64) (le : start.val ≤ pos.val) (small : n.val < 2^31) :
    (if pos = start then ok (Err refusal.Refusal.DescriptorOrigin)
     else do
       let x ← lift (UScalar.cast .U32 n)
       ok (Ok (x, pos))) ⦃ r => Scanned start.val pos.val n.val [] r ⦄ := by
  split
  · rename_i eq
    simp [eq, Scanned]
  · rename_i ne
    have : start.val ≠ pos.val := fun h => ne (UScalar.eq_of_val_eq h.symm)
    simp [lift, Scanned, value]
    scalar_tac

private theorem number_loop (text : Slice U8) (start pos : Usize) (n : U64)
    (le : start.val ≤ pos.val) (small : n.val < 2^31) :
    descriptor.number_loop text start n pos ⦃ r =>
      Scanned start.val pos.val n.val
        (((bytes text.val).drop pos.val).takeWhile decimalDigit) r ⦄ := by
  unfold descriptor.number_loop
  dsimp only
  split
  swap
  · rename_i done
    have past : (bytes text.val).length ≤ pos.val := by
      rw [bytes_length]; exact Nat.le_of_not_gt done
    rw [List.drop_eq_nil_of_le past, List.takeWhile_nil]
    exact stop start pos n le small
  rename_i more
  have lt : pos.val < text.val.length := more
  step as ⟨b, hb⟩
  rw [bytes, ← List.map_drop, List.drop_eq_getElem_cons lt, ← hb, List.map_cons,
    List.takeWhile_cons]
  have digit : decimalDigit (byte b) = true ↔ 48#u8 ≤ b ∧ b ≤ 57#u8 := by
    rw [decimalDigit, decide_eq_true_iff, byte_toNat]
    rfl
  by_cases yes : 48#u8 ≤ b ∧ b ≤ 57#u8
  · simp only [yes.1, yes.2, ite_true, digit.mpr yes]
    step as ⟨p, hp⟩
    step as ⟨d, hd⟩
    simp only [lift, Std.bind_ok]
    step as ⟨m, hm⟩
    have val : m.val = 10*n.val + ((byte b).toNat - 48) := by
      rw [byte_toNat]
      scalar_tac
    split
    · rename_i large
      simp only [WP.spec_ok, Scanned]
      right
      have lo : 2^31 ≤ m.val := by simpa [derive.HARDENED] using large
      exact lo.trans (by rw [val]; exact grows _ _)
    rename_i ok
    have fits : m.val < 2^31 := by simpa [derive.HARDENED] using ok
    step as ⟨j, hj⟩
    apply WP.spec_mono (number_loop text start j m (by omega) fits)
    rintro (⟨x, y⟩ | e) result <;>
      simp only [Scanned, bytes, ← List.map_drop, hj, val, value, List.foldl_cons,
        List.length_cons] at result ⊢ <;> omega
  · simp only [ite_eq_right (mt digit.mp yes)]
    split
    · rename_i lo
      rw [ite_eq_right (fun hi => yes ⟨lo, hi⟩)]
      exact stop start pos n le small
    · exact stop start pos n le small
termination_by text.val.length - pos.val
decreasing_by simp_all; omega


private theorem decimal_digits (ds : List UInt8) (valid : ∀ b ∈ ds, decimalDigit b = true) :
    decimal ds = if ds = [] ∨ 2^31 ≤ value 0 ds then none else some (value 0 ds) := by
  have digits : (ds.mapM fun b => if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48) else none) =
      some (ds.map fun b => b.toNat - 48) := by
    induction ds with
    | nil => rfl
    | cons b ds ih =>
      have lo : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := of_decide_eq_true (valid b (by simp))
      simp [List.mapM_cons, lo, ih (fun c h => valid c (by simp [h]))]
  unfold decimal
  simp only [digits, Option.bind_eq_bind, Option.bind_some, List.foldl_map, value]
  split_ifs <;> simp_all; omega

/-- The returned cursor follows the maximal decimal prefix, including any leading zeroes. -/
theorem number_spec (text : Slice U8) (start : Usize) :
    descriptor.number text start ⦃ r =>
      let ds := ((bytes text.val).drop start.val).takeWhile decimalDigit
      match r with
      | Ok (m, j) => decimal ds = some m.val ∧ j.val = start.val + ds.length ∧
          m.val < 2^31 ∧ start.val < j.val
      | Err _ => decimal ds = none ⦄ := by
  unfold descriptor.number
  let ds := ((bytes text.val).drop start.val).takeWhile decimalDigit
  have valid : ∀ b ∈ ds, decimalDigit b = true := by
    unfold ds
    generalize (bytes text.val).drop start.val = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.takeWhile_cons]
      split <;> simp_all
  apply WP.spec_mono (number_loop text start start 0#u64 (by simp) (by simp))
  rintro (⟨m, j⟩ | e) result
  · change m.val = value 0 ds ∧ m.val < 2^31 ∧ j.val = start.val + ds.length ∧ start.val < j.val at result
    obtain ⟨eq, lt, next, more⟩ := result
    refine ⟨?_, next, lt, more⟩
    rw [decimal_digits ds valid, ← eq, ite_eq_right]
    rintro (nil | large)
    · simp [nil] at next; omega
    · omega
  · change decimal ds = none
    rw [decimal_digits ds valid, ite_eq_left]
    rcases result with empty | large
    · left; exact List.length_eq_zero_iff.mp (by change start.val = start.val + ds.length at empty; omega)
    · exact .inr large

end Proofs.Shared
