import OxivaultSigner.Proofs.Shared
import OxivaultSigner.Proofs.Keys

/-! # BIP-48 claims on shared inputs and outputs -/

open Aeneas Aeneas.Std Result
open core_rs
open Spec Spec.Shared

namespace Proofs.Shared

def sharedOrigin (fp : List UInt8) (a : Nat) (b : Bool) (i : Nat) :=
  fp ++ (accountPath a ++ [if b then 1 else 0, i]).flatMap (littleEndian 4)

/-- This reader rejects every other origin, including trailing bytes and hardened indices. -/
theorem shared_path_spec (value : Slice U8) (a : U32) (ha : a.val < 2 ^ 31) :
    shared_review.shared_path value a ⦃ r =>
      let bytes := Meaning.bytes value.val
      match r with
      | .Ok path => path.account = a ∧ path.taproot = false ∧ path.index.val < 2 ^ 31 ∧
          bytes = sharedOrigin (bytes.take 4) a.val path.change path.index.val
      | .Err _ => ∀ b i, i < 2 ^ 31 → (bytes.take 4).length = 4 →
          bytes ≠ sharedOrigin (bytes.take 4) a.val b i ⦄ := by
  unfold shared_review.shared_path
  step as ⟨r0, h0⟩
  rw [← h0]
  have h31 : derive.HARDENED.val = 2 ^ 31 := by simp [derive.HARDENED]
  step as ⟨r, r1, h1⟩
  have known : ∀ b i, i < 2 ^ 31 →
      left r0 = sharedOrigin ((left r0).take 4) a.val b i →
      left r0 = (left r0).take 4 ++ (littleEndian 4 (2^31 + 48) ++
        (littleEndian 4 (2^31 + 1) ++ (littleEndian 4 (2^31 + a.val) ++
        (littleEndian 4 (2^31 + 2) ++ (littleEndian 4 (if b then 1 else 0) ++
        littleEndian 4 i))))) := by
    simp [sharedOrigin, accountPath]
  rcases r with fp | e
  swap
  · question_mark
    exact fun b i hi four eq => h1 _ _ four (known b i hi eq)
  question_mark
  obtain ⟨g1, h1⟩ := h1
  have fp_is : (left r0).take 4 = Meaning.bytes fp.val := by
    rw [h1]; exact List.take_left' g1
  rw [fp_is] at known ⊢
  replace known := fun b i hi eq => List.append_cancel_left (h1.symm.trans (known b i hi eq))
  step as ⟨r, r2, h2⟩
  rcases r with purpose | e
  swap
  · question_mark
    exact fun b i hi _ eq => h2 _ _ (show (2^31 + 48) < 2 ^ 32 by omega)
      (known b i hi eq)
  question_mark
  obtain ⟨g2, h2⟩ := h2
  replace known := fun b i hi eq =>
    unique_littleEndian 4 _ _ _ _ g2 (show (2^31 + 48) < 2 ^ 32 by omega)
      (h2.symm.trans (known b i hi eq))
  step as ⟨c2, hc2⟩
  split
  · simp only [WP.spec_ok]
    intro b i hi _ eq
    have := (known b i hi eq).1
    scalar_tac
  rename_i correct2
  have val2 : purpose.val = (2^31 + 48) := by
    have same : purpose.val = c2.val := by simpa using correct2
    rw [same, hc2, h31]
  replace known := fun b i hi eq => (known b i hi eq).2
  step as ⟨r, r3, h3⟩
  rcases r with coin | e
  swap
  · question_mark
    exact fun b i hi _ eq => h3 _ _ (show (2^31 + 1) < 2 ^ 32 by omega)
      (known b i hi eq)
  question_mark
  obtain ⟨g3, h3⟩ := h3
  replace known := fun b i hi eq =>
    unique_littleEndian 4 _ _ _ _ g3 (show (2^31 + 1) < 2 ^ 32 by omega)
      (h3.symm.trans (known b i hi eq))
  step as ⟨c3, hc3⟩
  split
  · simp only [WP.spec_ok]
    intro b i hi _ eq
    have := (known b i hi eq).1
    scalar_tac
  rename_i correct3
  have val3 : coin.val = (2^31 + 1) := by
    have same : coin.val = c3.val := by simpa using correct3
    rw [same, hc3, h31]
  replace known := fun b i hi eq => (known b i hi eq).2
  step as ⟨r, r4, h4⟩
  rcases r with account | e
  swap
  · question_mark
    exact fun b i hi _ eq => h4 _ _ (show (2^31 + a.val) < 2 ^ 32 by omega)
      (known b i hi eq)
  question_mark
  obtain ⟨g4, h4⟩ := h4
  replace known := fun b i hi eq =>
    unique_littleEndian 4 _ _ _ _ g4 (show (2^31 + a.val) < 2 ^ 32 by omega)
      (h4.symm.trans (known b i hi eq))
  step as ⟨c4, hc4⟩
  split
  · simp only [WP.spec_ok]
    intro b i hi _ eq
    have := (known b i hi eq).1
    scalar_tac
  rename_i correct4
  have val4 : account.val = (2^31 + a.val) := by
    have same : account.val = c4.val := by simpa using correct4
    rw [same, hc4, h31]
  replace known := fun b i hi eq => (known b i hi eq).2
  step as ⟨r, r5, h5⟩
  rcases r with kind | e
  swap
  · question_mark
    exact fun b i hi _ eq => h5 _ _ (show (2^31 + 2) < 2 ^ 32 by omega)
      (known b i hi eq)
  question_mark
  obtain ⟨g5, h5⟩ := h5
  replace known := fun b i hi eq =>
    unique_littleEndian 4 _ _ _ _ g5 (show (2^31 + 2) < 2 ^ 32 by omega)
      (h5.symm.trans (known b i hi eq))
  step as ⟨c5, hc5⟩
  split
  · simp only [WP.spec_ok]
    intro b i hi _ eq
    have := (known b i hi eq).1
    scalar_tac
  rename_i correct5
  have val5 : kind.val = (2^31 + 2) := by
    have same : kind.val = c5.val := by simpa using correct5
    rw [same, hc5, h31]
  replace known := fun b i hi eq => (known b i hi eq).2
  step as ⟨r, r6, h6⟩
  rcases r with branch | e
  swap
  · question_mark
    exact fun b i hi _ eq => h6 _ _ (show (if b then 1 else 0) < 2 ^ 32 by split <;> decide)
      (known b i hi eq)
  question_mark
  obtain ⟨g6, h6⟩ := h6
  replace known := fun b i hi eq =>
    unique_littleEndian 4 _ _ _ _ g6 (show (if b then 1 else 0) < 2 ^ 32 by split <;> decide)
      (h6.symm.trans (known b i hi eq))
  have small : ∀ b i, i < 2 ^ 31 →
      left r0 = sharedOrigin (Meaning.bytes fp.val) a.val b i → branch.val ≤ 1 := by
    intro b i hi eq
    have same : branch.val = if b then 1 else 0 := (known b i hi eq).1
    rw [same]
    split <;> decide
  step as ⟨r, r7, h7⟩
  rcases r with index | e
  swap
  · question_mark
    exact fun b i hi _ eq => h7 _ [] (show i < 2 ^ 32 by omega)
      ((known b i hi eq).2.trans (List.append_nil _).symm)
  question_mark
  obtain ⟨g7, h7⟩ := h7
  replace known := fun b i hi eq =>
    unique_littleEndian 4 _ _ _ _ g7 (show i < 2 ^ 32 by omega)
      (h7.symm.trans ((known b i hi eq).2.trans (List.append_nil _).symm))
  step as ⟨r, h8⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun b i hi _ eq => h8 (known b i hi eq).2
  question_mark
  split
  · simp only [WP.spec_ok]
    intro b i hi _ eq
    have := small b i hi eq
    scalar_tac
  split
  · simp only [WP.spec_ok]
    intro b i hi _ eq
    have := (known b i hi eq).1
    scalar_tac
  have branch_is : branch.val = if decide (branch = 1#u32) then 1 else 0 := by
    by_cases b : branch = 1#u32
    · simp [b]
    · have : branch.val ≠ 1 := fun h => b (UScalar.eq_of_val_eq h)
      simp only [b, decide_false, Bool.false_eq_true, ite_false]
      scalar_tac
  simp only [WP.spec_ok]
  rename_i _ normal
  rw [ge_iff_le, UScalar.le_equiv, h31] at normal
  refine ⟨trivial, trivial, Nat.lt_of_not_ge normal, ?_⟩
  rw [h1, h2, h3, h4, h5, h6, h7, h8, List.append_nil]
  simp only [id, val2, val3, val4, val5]
  rw [branch_is]
  simp [sharedOrigin, accountPath]

end Proofs.Shared
