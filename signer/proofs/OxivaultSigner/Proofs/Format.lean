import OxivaultSigner.Proofs.Words
import OxivaultSigner.Spec.Transaction

/-!
# The transaction format can be read in only one way

Each piece of the format says where it ends, so bytes that start with one written value start
with no other. Pure facts about the specification: no Rust here.
-/

namespace Proofs

open Spec

/-- If two written values start the same bytes, they are the same value, and so is what follows. -/
def Unique {α : Type} (good : α → Prop) (write : α → List UInt8) : Prop :=
  ∀ a b r s, good a → good b → write a ++ r = write b ++ s → a = b ∧ r = s

theorem byte_inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : UInt8.ofNat a = UInt8.ofNat b) : a = b := by
  have := congrArg UInt8.toNat h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem littleEndian_inj {count a b : Nat} (ha : a < 256 ^ count) (hb : b < 256 ^ count)
    (h : littleEndian count a = littleEndian count b) : a = b := by
  induction count generalizing a b with
  | zero => simp at ha hb; omega
  | succ count ih =>
    simp only [littleEndian, List.cons.injEq] at h
    have h1 := byte_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h.1
    have h2 := ih (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega) h.2
    omega

theorem unique_littleEndian (count : Nat) :
    Unique (· < 256 ^ count) (littleEndian count) := by
  intro a b r s ha hb h
  obtain ⟨ h1, h2 ⟩ := List.append_inj h (by simp)
  exact ⟨ littleEndian_inj ha hb h1, h2 ⟩

theorem unique_compactSize : Unique (· < 2 ^ 64) compactSize := by
  intro a b r s ha hb h
  have two := unique_littleEndian 2 a b r s
  have four := unique_littleEndian 4 a b r s
  have eight := unique_littleEndian 8 a b r s
  have one (n : Nat) (hn : n < 0xfd) : littleEndian 1 n = [UInt8.ofNat n] := by
    simp [littleEndian, Nat.mod_eq_of_lt (show n < 256 by omega)]
  have mark (n m : Nat) (hn : n < 0xfd) (hm : 0xfd ≤ m) (hm' : m < 256) :
      UInt8.ofNat n ≠ UInt8.ofNat m := fun e => by
    have := byte_inj (by omega) hm' e
    omega
  have fd (n : Nat) (hn : n < 0xfd) := mark n 0xfd hn (by decide) (by decide)
  have fe (n : Nat) (hn : n < 0xfd) := mark n 0xfe hn (by decide) (by decide)
  have ff (n : Nat) (hn : n < 0xfd) := mark n 0xff hn (by decide) (by decide)
  simp only [compactSize] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  all_goals
    simp only [*, List.cons_append, List.nil_append, List.cons.injEq] at h
  all_goals first
    | exact ⟨ byte_inj (by omega) (by omega) h.1, h.2 ⟩
    | exact two (by norm_num; omega) (by norm_num; omega) h.2
    | exact four (by norm_num; omega) (by norm_num; omega) h.2
    | exact eight (by norm_num; omega) (by norm_num; omega) h.2
    | exact absurd h.1 (fd _ ‹_›)
    | exact absurd h.1 (fe _ ‹_›)
    | exact absurd h.1 (ff _ ‹_›)
    | exact absurd h.1.symm (fd _ ‹_›)
    | exact absurd h.1.symm (fe _ ‹_›)
    | exact absurd h.1.symm (ff _ ‹_›)
    | exact absurd h.1 (by decide)

theorem unique_script : Unique (·.length < 2 ^ 64) scriptBytes := by
  intro a b r s ha hb h
  simp only [scriptBytes, List.append_assoc] at h
  obtain ⟨ h1, h2 ⟩ := unique_compactSize _ _ _ _ ha hb h
  exact List.append_inj h2 h1

theorem unique_input : Unique Input.Fits Input.bytes := by
  rintro ⟨ t, v, c, q ⟩ ⟨ t', v', c', q' ⟩ r s ⟨ ht, hv, hc, hq ⟩ ⟨ ht', hv', hc', hq' ⟩ h
  simp only [Input.bytes, List.append_assoc] at *
  obtain ⟨ rfl, h1 ⟩ := List.append_inj h (by simp [ht, ht'])
  obtain ⟨ rfl, h2 ⟩ := unique_littleEndian 4 _ _ _ _ (by norm_num; omega) (by norm_num; omega) h1
  obtain ⟨ rfl, h3 ⟩ := unique_script _ _ _ _ hc hc' h2
  obtain ⟨ rfl, h4 ⟩ := unique_littleEndian 4 _ _ _ _ (by norm_num; omega) (by norm_num; omega) h3
  exact ⟨ rfl, h4 ⟩

theorem unique_output : Unique Output.Fits Output.bytes := by
  rintro ⟨ a, c ⟩ ⟨ a', c' ⟩ r s ⟨ ha, hc ⟩ ⟨ ha', hc' ⟩ h
  simp only [Output.bytes, List.append_assoc] at *
  obtain ⟨ rfl, h1 ⟩ := unique_littleEndian 8 _ _ _ _ (by norm_num; omega) (by norm_num; omega) h
  obtain ⟨ rfl, h2 ⟩ := unique_script _ _ _ _ hc hc' h1
  exact ⟨ rfl, h2 ⟩

/-- The same for `count` values in a row. -/
theorem unique_many {α : Type} {good : α → Prop} {write : α → List UInt8}
    (one : Unique good write) (count : Nat) :
    Unique (fun l : List α => l.length = count ∧ ∀ a ∈ l, good a) (·.flatMap write) := by
  intro a b r s ha hb h
  induction count generalizing a b with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp ha.1
    obtain rfl := List.length_eq_zero_iff.mp hb.1
    simpa using h
  | succ count ih =>
    obtain ⟨ x, xs, rfl ⟩ := List.exists_cons_of_length_eq_add_one ha.1
    obtain ⟨ y, ys, rfl ⟩ := List.exists_cons_of_length_eq_add_one hb.1
    simp only [List.flatMap_cons, List.append_assoc, List.length_cons, Nat.add_right_cancel_iff,
      List.mem_cons, forall_eq_or_imp] at h ha hb
    obtain ⟨ rfl, h1 ⟩ := one _ _ _ _ ha.2.1 hb.2.1 h
    obtain ⟨ rfl, h2 ⟩ := ih xs ys ⟨ ha.1, ha.2.2 ⟩ ⟨ hb.1, hb.2.2 ⟩ h1
    exact ⟨ rfl, h2 ⟩

/-- The bytes of a transaction determine it. -/
theorem encodes_unique {bytes : List UInt8} {t t' : Transaction}
    (h : Encodes bytes t) (h' : Encodes bytes t') : t = t' := by
  obtain ⟨ ⟨ hv, hl, -, hi, ho, hI, hO ⟩, e ⟩ := h
  obtain ⟨ ⟨ hv', hl', -, hi', ho', hI', hO' ⟩, e' ⟩ := h'
  obtain ⟨ v, i, o, l ⟩ := t
  obtain ⟨ v', i', o', l' ⟩ := t'
  have h := e.trans e'.symm
  simp only [Transaction.bytes, List.append_assoc] at *
  obtain ⟨ rfl, h1 ⟩ := unique_littleEndian 4 _ _ _ _ (by norm_num; omega) (by norm_num; omega) h
  obtain ⟨ n2, h2 ⟩ := unique_compactSize _ _ _ _ hi hi' h1
  obtain ⟨ rfl, h3 ⟩ := unique_many unique_input _ _ _ _ _ ⟨ n2, hI ⟩ ⟨ rfl, hI' ⟩ h2
  obtain ⟨ n4, h4 ⟩ := unique_compactSize _ _ _ _ ho ho' h3
  obtain ⟨ rfl, h5 ⟩ := unique_many unique_output _ _ _ _ _ ⟨ n4, hO ⟩ ⟨ rfl, hO' ⟩ h4
  have := littleEndian_inj (count := 4) (by norm_num; omega) (by norm_num; omega) h5
  simp [this]

end Proofs
