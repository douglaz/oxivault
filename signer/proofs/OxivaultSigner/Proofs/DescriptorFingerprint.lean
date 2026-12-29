import OxivaultSigner.Proofs.Shared

/-! # Reading the eight hexadecimal characters of a signer fingerprint -/

open Aeneas Aeneas.Std Result core_rs
open core.result.Result (Ok Err)
open Spec.Shared Meaning

namespace Proofs.Shared

private def digit (b : UInt8) :=
  ((ascii "0123456789abcdefABCDEF").idxOf? b).map fun d => if d < 16 then d else d - 6

private theorem ranges : ∀ b : UInt8, digit b =
    if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48)
    else if 97 ≤ b.toNat ∧ b.toNat ≤ 102 then some (b.toNat - 97 + 10)
    else if 65 ≤ b.toNat ∧ b.toNat ≤ 70 then some (b.toNat - 65 + 10)
    else none := by decide +kernel

private theorem hex_spec (b : U8) :
    descriptor.hex b ⦃ r => match r with
    | Ok d => d.val < 16 ∧ digit (byte b) = some d.val
    | Err _ => digit (byte b) = none ⦄ := by
  unfold descriptor.hex
  repeat' first | split | step | scalar_tac
  all_goals simp only [WP.spec_ok, ranges]
  all_goals split_ifs <;> simp [byte_toNat] at * <;> omega

private theorem pair_spec (a b : U8) :
    descriptor.hex_pair a b ⦃ r => match r with
    | Ok d => ∃ x y, digit (byte a) = some x ∧ digit (byte b) = some y ∧
        byte d = UInt8.ofNat (16 * x + y)
    | Err _ => digit (byte a) = none ∨ digit (byte b) = none ⦄ := by
  unfold descriptor.hex_pair
  step with hex_spec a as ⟨r, ha⟩
  rcases r with x | e
  swap
  · question_mark; exact .inl ha
  question_mark
  obtain ⟨small, ha⟩ := ha
  step as ⟨z, hz⟩
  step with hex_spec b as ⟨r, hb⟩
  rcases r with y | e
  swap
  · question_mark; exact .inr hb
  question_mark
  obtain ⟨few, hb⟩ := hb
  step as ⟨d, hd⟩
  refine ⟨_, _, ha, hb, UInt8.toNat_inj.mp ?_⟩
  rw [byte_toNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega




theorem fingerprint_spec (digits : Slice U8) (len : digits.val.length = 8) :
    descriptor.fingerprint digits ⦃ r => match r with
    | Ok fp => fingerprint (bytes digits.val) = some (bytes fp.val)
    | Err _ => fingerprint (bytes digits.val) = none ⦄ := by
  have all : digits.val = [(getElem digits.val 0 (by omega)), (getElem digits.val 1 (by omega)),
    (getElem digits.val 2 (by omega)), (getElem digits.val 3 (by omega)),
    (getElem digits.val 4 (by omega)), (getElem digits.val 5 (by omega)),
    (getElem digits.val 6 (by omega)), (getElem digits.val 7 (by omega))] := by
    apply List.ext_getElem
    · simp [len]
    intro i h _
    rw [len] at h
    interval_cases i <;> rfl
  have form : fingerprint (bytes digits.val) =
      (([byte (getElem digits.val 0 (by omega)), byte (getElem digits.val 1 (by omega)),
        byte (getElem digits.val 2 (by omega)), byte (getElem digits.val 3 (by omega)),
        byte (getElem digits.val 4 (by omega)), byte (getElem digits.val 5 (by omega)),
        byte (getElem digits.val 6 (by omega)), byte (getElem digits.val 7 (by omega))]).mapM digit).bind (fun values =>
        (Spec.pieces 2 values).mapM fun row => do
          let a ← row[0]?
          let b ← row[1]?
          some (UInt8.ofNat (16*a + b))) := by
    unfold fingerprint
    simp only [bytes_length, len, ne_eq, not_true_eq_false, ite_false]
    conv => lhs; rw [all]
    rfl
  unfold descriptor.fingerprint
  simp only [form]
  step as ⟨a0, ha0⟩
  step as ⟨a1, ha1⟩
  step with pair_spec a0 a1 as ⟨r, pair⟩
  rw [ha0, ha1] at pair
  rcases r with d0 | e
  swap
  · question_mark
    rcases pair with h | h <;> simp [List.mapM_cons, h]
  question_mark
  obtain ⟨x0, x1, hd0, hd1, eq0⟩ := pair
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step with pair_spec a2 a3 as ⟨r, pair⟩
  rw [ha2, ha3] at pair
  rcases r with d1 | e
  swap
  · question_mark
    rcases pair with h | h <;> simp [List.mapM_cons, h, hd0, hd1]
  question_mark
  obtain ⟨x2, x3, hd2, hd3, eq1⟩ := pair
  step as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  step with pair_spec a4 a5 as ⟨r, pair⟩
  rw [ha4, ha5] at pair
  rcases r with d2 | e
  swap
  · question_mark
    rcases pair with h | h <;> simp [List.mapM_cons, h, hd0, hd1, hd2, hd3]
  question_mark
  obtain ⟨x4, x5, hd4, hd5, eq2⟩ := pair
  step as ⟨a6, ha6⟩
  step as ⟨a7, ha7⟩
  step with pair_spec a6 a7 as ⟨r, pair⟩
  rw [ha6, ha7] at pair
  rcases r with d3 | e
  swap
  · question_mark
    rcases pair with h | h <;> simp [List.mapM_cons, h, hd0, hd1, hd2, hd3, hd4, hd5]
  question_mark
  obtain ⟨x6, x7, hd6, hd7, eq3⟩ := pair
  simp only [List.mapM_cons, List.mapM_nil, hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7,
    Option.bind_eq_bind, Option.bind_some]
  change _ = some [byte d0, byte d1, byte d2, byte d3]
  rw [eq0, eq1, eq2, eq3]
  simp [pure, Spec.pieces, List.mapM_cons, List.range_succ]

end Proofs.Shared
