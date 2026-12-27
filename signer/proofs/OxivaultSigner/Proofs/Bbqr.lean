import OxivaultSigner.Proofs.Letters
import OxivaultSigner.Proofs.Equal
import OxivaultSigner.Proofs.Loops

/-! # Reading one part -/

open Aeneas Aeneas.Std Result
open core_rs.bbqr (Encoding)

namespace Proofs.Codes

open Spec (base16Alphabet base32Alphabet base36 ascii)

def e (encoding : Encoding) : Spec.Encoding := Meaning.encoding encoding

theorem byte_cases (c : U8) (p : UInt8 → Prop) (h : ∀ n < 256, c.val = n → p (UInt8.ofNat n)) :
    p (Meaning.byte c) := by
  have := h c.val (by scalar_tac) rfl
  rwa [show UInt8.ofNat c.val = Meaning.byte c from
    UInt8.toNat_inj.mp (by rw [byte_toNat, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac))]
    at this

def alphabet36 : List UInt8 := ascii "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"

theorem in_36 : ∀ b : UInt8, b ∈ alphabet36 ↔
    48 ≤ b.toNat ∧ b.toNat ≤ 57 ∨ 65 ≤ b.toNat ∧ b.toNat ≤ 90 := by decide +kernel
theorem in_32 : ∀ b : UInt8, b ∈ base32Alphabet ↔
    50 ≤ b.toNat ∧ b.toNat ≤ 55 ∨ 65 ≤ b.toNat ∧ b.toNat ≤ 90 := by decide +kernel
theorem in_16 : ∀ b : UInt8, b ∈ base16Alphabet ↔
    48 ≤ b.toNat ∧ b.toNat ≤ 57 ∨ 65 ≤ b.toNat ∧ b.toNat ≤ 70 := by decide +kernel

theorem at_36 : ∀ d : Fin 36, (alphabet36[d.val]!).toNat = if d.val < 10 then d.val + 48 else d.val + 55 := by
  decide +kernel
theorem at_32 : ∀ d : Fin 32, (base32Alphabet[d.val]!).toNat =
    if d.val < 26 then d.val + 65 else d.val + 24 := by decide +kernel
theorem at_16 : ∀ d : Fin 16, base16Alphabet[d.val]! = alphabet36[d.val]! := by decide +kernel

/-- What a function says that turns a letter into its value. -/
def IsDigit (letters : List UInt8) (c : U8) (d : U8) : Prop :=
  (d.val = 255 ∧ Meaning.byte c ∉ letters) ∨
  (d.val < letters.length ∧ letters[d.val]! = Meaning.byte c)

@[step]
theorem digit_36_spec (c : U8) : core_rs.bbqr.digit_36 c ⦃ d => IsDigit alphabet36 c d ⦄ := by
  unfold core_rs.bbqr.digit_36
  have none (h : ¬ (48 ≤ c.val ∧ c.val ≤ 57 ∨ 65 ≤ c.val ∧ c.val ≤ 90)) :
      IsDigit alphabet36 c core_rs.bbqr.NO_DIGIT :=
    .inl ⟨ by simp [core_rs.bbqr.NO_DIGIT], by rw [in_36]; exact h ⟩
  have some (d : U8) (h : d.val < 36) (h' : (if d.val < 10 then d.val + 48 else d.val + 55) = c.val) :
      IsDigit alphabet36 c d :=
    .inr ⟨ h, UInt8.toNat_inj.mp (by rw [at_36 ⟨ d.val, h ⟩, h']; rfl) ⟩
  split_ifs
  all_goals first
    | (exfalso; scalar_tac)
    | (simp only [WP.spec_ok]; exact none (by scalar_tac))
    | (step as ⟨ i, h1 ⟩; exact some i (by scalar_tac) (by split <;> scalar_tac))
    | (step as ⟨ i, h1 ⟩; step as ⟨ d, h2 ⟩; exact some d (by scalar_tac) (by split <;> scalar_tac))

@[step]
theorem digit_32_spec (c : U8) : core_rs.bbqr.digit_32 c ⦃ d => IsDigit base32Alphabet c d ⦄ := by
  unfold core_rs.bbqr.digit_32
  have none (h : ¬ (50 ≤ c.val ∧ c.val ≤ 55 ∨ 65 ≤ c.val ∧ c.val ≤ 90)) :
      IsDigit base32Alphabet c core_rs.bbqr.NO_DIGIT :=
    .inl ⟨ by simp [core_rs.bbqr.NO_DIGIT], by rw [in_32]; exact h ⟩
  have some (d : U8) (h : d.val < 32) (h' : (if d.val < 26 then d.val + 65 else d.val + 24) = c.val) :
      IsDigit base32Alphabet c d :=
    .inr ⟨ h, UInt8.toNat_inj.mp (by rw [at_32 ⟨ d.val, h ⟩, h']; rfl) ⟩
  split_ifs
  all_goals first
    | (exfalso; scalar_tac)
    | (simp only [WP.spec_ok]; exact none (by scalar_tac))
    | (step as ⟨ i, h1 ⟩; exact some i (by scalar_tac) (by split <;> scalar_tac))
    | (step as ⟨ i, h1 ⟩; step as ⟨ d, h2 ⟩; exact some d (by scalar_tac) (by split <;> scalar_tac))

@[step]
theorem width_spec (encoding : Encoding) :
    core_rs.bbqr.width encoding ⦃ w => w.val = width (e encoding) ⦄ := by
  cases encoding <;> simp [core_rs.bbqr.width, e, Meaning.encoding, width]

theorem alphabet_length (encoding : Spec.Encoding) :
    (alphabet encoding).length = 2 ^ width encoding := by cases encoding <;> rfl

@[step]
theorem digit_spec (encoding : Encoding) (c : U8) :
    core_rs.bbqr.digit encoding c ⦃ d => IsDigit (alphabet (e encoding)) c d ⦄ := by
  unfold core_rs.bbqr.digit
  cases encoding
  · simp only
    step as ⟨ d, h ⟩
    have sub : ∀ b ∈ base16Alphabet, b ∈ alphabet36 := by decide +kernel
    split
    · rename_i lt
      have lt : d.val < 16 := by scalar_tac
      simp only [WP.spec_ok]
      rcases h with ⟨ h, - ⟩ | ⟨ -, h ⟩
      · omega
      · exact .inr ⟨ lt, (at_16 ⟨ d.val, lt ⟩).trans h ⟩
    · rename_i ge
      have ge : 16 ≤ d.val := by scalar_tac
      simp only [WP.spec_ok]
      refine .inl ⟨ by simp [core_rs.bbqr.NO_DIGIT], ?_ ⟩
      rcases h with ⟨ -, h ⟩ | ⟨ lt, h ⟩
      · exact fun mem => h (sub _ mem)
      · show Meaning.byte c ∉ base16Alphabet
        have lt : d.val < 36 := lt
        have := at_36 ⟨ d.val, lt ⟩
        rw [in_16, ← h, this]
        simp only
        split <;> omega
  · exact digit_32_spec c
  · exact digit_32_spec c

/-! ## All letters of a part -/

/-- The values of some letters, if each of them has one. -/
def Valued (letters : List UInt8) (l : List U8) (v : List Nat) : Prop :=
  l.length = v.length ∧ ∀ k < v.length, v.getD k 0 < letters.length ∧
    letters[v.getD k 0]! = Meaning.byte l[k]!

theorem valued_text {letters : List UInt8} {l : List U8} {v : List Nat} (h : Valued letters l v) :
    Meaning.bytes l = v.map fun d => letters[d]! := by
  apply List.ext_getElem
  · simp [Meaning.bytes, h.1]
  · intro k h1 h2
    have lt : k < v.length := by simpa using h2
    have := (h.2 k lt).2
    simp only [Meaning.bytes, List.getElem_map]
    rw [getElem!_pos l k (by rw [h.1]; exact lt), List.getD_eq_getElem _ _ lt] at this
    exact this.symm

theorem alphabet_injective (encoding : Spec.Encoding) {a b : Nat} (ha : a < 2 ^ width encoding)
    (hb : b < 2 ^ width encoding) (h : (alphabet encoding)[a]! = (alphabet encoding)[b]!) : a = b := by
  have h32 : ∀ a b : Fin 32, base32Alphabet[a.val]! = base32Alphabet[b.val]! → a = b := by decide +kernel
  have h16 : ∀ a b : Fin 16, base16Alphabet[a.val]! = base16Alphabet[b.val]! → a = b := by decide +kernel
  cases encoding
  · exact congrArg Fin.val (h16 ⟨ a, ha ⟩ ⟨ b, hb ⟩ h)
  · exact congrArg Fin.val (h32 ⟨ a, ha ⟩ ⟨ b, hb ⟩ h)
  · exact congrArg Fin.val (h32 ⟨ a, ha ⟩ ⟨ b, hb ⟩ h)

/-- The values of the letters for some bytes are those that the bytes give. -/
theorem valued_write (encoding : Spec.Encoding) {l : List U8} {data : List UInt8}
    (h : Meaning.bytes l = encoding.write data) :
    Valued (alphabet encoding) l (values encoding data) := by
  rw [write_eq] at h
  have len : l.length = (values encoding data).length := by
    simpa [Meaning.bytes] using congrArg List.length h
  refine ⟨ len, fun k lt => ⟨ by rw [alphabet_length]; exact values_lt _ _ _, ?_ ⟩ ⟩
  have : (Meaning.bytes l)[k]? = _ := congrArg (·[k]?) h
  simp only [Meaning.bytes, List.getElem?_map, List.getElem?_eq_getElem lt,
    List.getElem?_eq_getElem (show k < l.length by omega), Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos l k (by omega), List.getD_eq_getElem _ _ lt, this]

/-! ## The size of the data -/

theorem data_size_loop_spec (encoding : Encoding) (data : Slice U8) (good : Bool)
    (iter : core.ops.range.Range Usize) (hend : iter.end.val = data.val.length) :
    core_rs.bbqr.data_size_loop iter encoding data good ⦃ r => r = true ↔ good = true ∧
      ∀ k, iter.start.val ≤ k → k < data.val.length →
        Meaning.byte data.val[k]! ∈ alphabet (e encoding) ⦄ := by
  unfold core_rs.bbqr.data_size_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ c, hc ⟩
    step as ⟨ d, hd ⟩
    have hc : c = data.val[iter.start.val]! := by
      rw [getElem!_pos data.val _ (by omega)]; exact hc
    have split_here (p : Nat → Prop) : (∀ k, iter.start.val ≤ k → k < data.val.length → p k) ↔
        p iter.start.val ∧ ∀ k, iter'.start.val ≤ k → k < data.val.length → p k := by
      rw [hs]
      constructor
      · exact fun h => ⟨ h _ le_rfl (by omega), fun k a b => h k (by omega) b ⟩
      · rintro ⟨ h1, h2 ⟩ k a b
        rcases Nat.eq_or_lt_of_le a with rfl | a
        · exact h1
        · exact h2 k a b
    split
    · rename_i none
      apply WP.spec_mono (data_size_loop_spec encoding data false iter' (by rw [he, hend]))
      intro r hr
      rw [hr, split_here, ← hc]
      have : Meaning.byte c ∉ alphabet (e encoding) := by
        rcases hd with ⟨ -, h ⟩ | ⟨ h, - ⟩
        · exact h
        · rw [none, alphabet_length] at h
          cases encoding <;> simp [e, Meaning.encoding, width, core_rs.bbqr.NO_DIGIT] at h
      simp [this]
    · rename_i some
      apply WP.spec_mono (data_size_loop_spec encoding data good iter' (by rw [he, hend]))
      intro r hr
      rw [hr, split_here, ← hc]
      have : Meaning.byte c ∈ alphabet (e encoding) := by
        rcases hd with ⟨ h, - ⟩ | ⟨ lt, h ⟩
        · exact absurd (UScalar.eq_of_val_eq (by rw [h]; simp [core_rs.bbqr.NO_DIGIT])) some
        · rw [← h, getElem!_pos (alphabet (e encoding)) _ lt]; exact List.getElem_mem _
      simp [this]
  · simp only [WP.spec_ok]
    exact ⟨ fun h => ⟨ h, fun k a b => by omega ⟩, fun h => h.1 ⟩
termination_by iter.end.val - iter.start.val
decreasing_by all_goals rw [he, hs]; omega

theorem mem_get {l : List UInt8} {x : UInt8} (h : x ∈ l) : ∃ i < l.length, l[i]! = x := by
  obtain ⟨ i, lt, rfl ⟩ := List.getElem_of_mem h
  exact ⟨ i, lt, getElem!_pos l i lt ⟩

/-- If all letters have a value, there is the list of the values. -/
theorem valued {letters : List UInt8} {l : List U8}
    (h : ∀ k < l.length, Meaning.byte l[k]! ∈ letters) : ∃ v, Valued letters l v := by
  have (k : Fin l.length) : ∃ i, i < letters.length ∧ letters[i]! = Meaning.byte l[k.val]! :=
    mem_get (h k.val k.isLt)
  choose f hf using this
  refine ⟨ List.ofFn f, by simp, fun k lt => ?_ ⟩
  have lt : k < l.length := by simpa using lt
  rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_ofFn]
  exact hf ⟨ k, lt ⟩

theorem data_size_spec (encoding : Encoding) (data : Slice U8) :
    core_rs.bbqr.data_size encoding data ⦃ r =>
      match r with
      | .Ok size => ∃ d, d ≠ [] ∧ d.length = size.val ∧ size.val ≤ 2685 ∧
          data.val.length ≤ 4296 ∧
          Meaning.bytes data.val = (e encoding).write d
      | .Err _ => ∀ d, d ≠ [] → data.val.length ≤ 4296 →
          Meaning.bytes data.val ≠ (e encoding).write d ⦄ := by
  unfold core_rs.bbqr.data_size
  have wide : 4 ≤ width (e encoding) ∧ width (e encoding) ≤ 5 := by
    cases encoding <;> simp [e, Meaning.encoding, width]
  step as ⟨ b, hb ⟩
  split
  · rename_i empty
    simp only [WP.spec_ok]
    intro d some _ h
    have : data.val = [] := by simpa [hb] using empty
    have h := congrArg List.length h
    rw [this, write_eq] at h
    have pos := List.length_pos_iff.mpr some
    have := Nat.div_pos (show width (e encoding) ≤ 8 * d.length + width (e encoding) - 1 by omega)
      (show 0 < width (e encoding) by omega)
    simp [Meaning.bytes, values_length] at h
    omega
  rename_i some
  have some : 0 < data.val.length := by
    apply List.length_pos_iff.mpr
    simpa [hb] using some
  split
  · rename_i long
    simp only [WP.spec_ok]
    intro _ _ short
    have : 4296 < data.val.length := by simpa [core_rs.bbqr.MAX_LETTERS] using long
    omega
  rename_i short
  have short : data.val.length ≤ 4296 := by simpa [core_rs.bbqr.MAX_LETTERS] using short
  step as ⟨ w, hw ⟩
  have bound : data.val.length * w.val ≤ 4296 * 5 := Nat.mul_le_mul short (by omega)
  step as ⟨ bits, h1 ⟩
  step as ⟨ i4, h2 ⟩
  step as ⟨ c, hc ⟩
  step as ⟨ last, hl ⟩
  -- The first of the three conditions, as one statement.
  have good : (if bits >= 8#usize then (do
        let i6 ← bits % 8#usize
        if i6 < w then (do
          let i7 ← 1#u8 <<< i6
          let i8 ← last % i7
          ok (decide (i8 = 0#u8))) else ok false) else ok false) ⦃ b => b = true ↔
      8 ≤ bits.val ∧ bits.val % 8 < w.val ∧ last.val % 2 ^ (bits.val % 8) = 0 ⦄ := by
    split
    · step as ⟨ i6, h3 ⟩
      split
      · step as ⟨ i7, h4, h5 ⟩
        have : i7.val = 2 ^ (bits.val % 8) := by
          rw [h4, h3, Nat.shiftLeft_eq, Nat.one_mul]
          apply Nat.mod_eq_of_lt
          have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show bits.val % 8 ≤ 7 by omega)
          scalar_tac
        have power := Nat.pow_pos (n := bits.val % 8) (show 0 < 2 by decide)
        step as ⟨ i8, h6 ⟩
        simp only [decide_eq_true_eq]
        rw [this] at h6
        constructor
        · intro zero
          exact ⟨ by scalar_tac, by scalar_tac, by rw [← h6, zero]; rfl ⟩
        · exact fun h => UScalar.eq_of_val_eq (by rw [h6, h.2.2]; rfl)
      · simp only [WP.spec_ok]
        constructor
        · simp
        · rintro ⟨ -, h, - ⟩; scalar_tac
    · simp only [WP.spec_ok]
      constructor
      · simp
      · rintro ⟨ h, - ⟩; scalar_tac
  step with good as ⟨ good, hgood ⟩
  step with data_size_loop_spec encoding data good { start := 0#usize, «end» := data.len }
    (by simp) as ⟨ all, hall ⟩
  rw [hgood, hw] at hall
  have hc : c = data.val[data.val.length - 1]! := by
    rw [getElem!_pos data.val _ (by omega), hc]; simp [h2]
  -- The value of the last letter.
  have ends {v : List Nat} (hv : Valued (alphabet (e encoding)) data.val v) :
      last.val = v.getD (v.length - 1) 0 := by
    have h := hv.2 (v.length - 1) (by have := hv.1; omega)
    rw [← hv.1, ← hc] at h
    rcases hl with ⟨ -, none ⟩ | ⟨ lt, same ⟩
    · rw [← h.2, getElem!_pos (alphabet (e encoding)) _ h.1] at none
      exact absurd (List.getElem_mem _) none
    · rw [← hv.1]
      rw [alphabet_length] at lt h
      exact alphabet_injective _ lt h.1 (same.trans h.2.symm)
  split
  · rename_i yes
    obtain ⟨ ⟨ enough, fewer, zero ⟩, every ⟩ := hall.mp yes
    step as ⟨ size, h7 ⟩
    obtain ⟨ v, hv ⟩ := valued (fun k lt => every k (Nat.zero_le _) lt)
    have lt (k : Nat) : v.getD k 0 < 2 ^ width (e encoding) := by
      by_cases h : k < v.length
      · rw [← alphabet_length]; exact (hv.2 k h).1
      · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.pow_pos (by decide)
    have bits_are : bits.val = v.length * width (e encoding) := by rw [h1, hw, ← hv.1]; rfl
    rw [ends hv, bits_are] at zero
    rw [bits_are] at fewer enough
    refine ⟨ bytesFrom (width (e encoding)) v, ?_, ?_, ?_, short, ?_ ⟩
    · apply List.length_pos_iff.mp; rw [bytesFrom_length]; omega
    · rw [bytesFrom_length, h7, bits_are]
    · have : bits.val ≤ 21480 := by rw [h1]; exact bound
      omega
    · rw [write_eq, written_back _ v lt fewer zero]; exact valued_text hv
  · rename_i no
    simp only [WP.spec_ok]
    intro d some _ h
    apply no
    have hv := valued_write _ h
    have pos := List.length_pos_iff.mpr some
    have len := values_length (e encoding) d
    have bits_are : bits.val = (values (e encoding) d).length * width (e encoding) := by
      rw [h1, hw, ← hv.1]; rfl
    refine hall.mpr ⟨ ⟨ ?_, ?_, ?_ ⟩, fun k _ lt => ?_ ⟩
    · rw [bits_are, len]
      cases encoding <;> simp only [e, Meaning.encoding, width] <;> omega
    · rw [bits_are, len]
      have five : (8 * d.length + 5 - 1) / 5 * 5 % 8 < 5 := by
        obtain ⟨ p, hp, lt ⟩ : ∃ p, (8 * d.length + 5 - 1) / 5 * 5 = 8 * d.length + p ∧ p < 5 :=
          ⟨ (8 * d.length + 5 - 1) / 5 * 5 - 8 * d.length, by omega, by omega ⟩
        rw [hp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact lt
      cases encoding
      · simp only [e, Meaning.encoding, width]; omega
      · exact five
      · exact five
    · rw [ends hv, bits_are]; exact padding _ d some
    · have := hv.2 k (by rw [← hv.1]; exact lt)
      rw [← this.2, getElem!_pos (alphabet (e encoding)) _ this.1]
      exact List.getElem_mem _

/-! ## One byte -/

theorem data_byte_spec (encoding : Encoding) (data : Slice U8) (i : Usize) (d : List UInt8)
    (h : Meaning.bytes data.val = (e encoding).write d) (short : data.val.length ≤ 4296)
    (lt : i.val < d.length) :
    core_rs.bbqr.data_byte encoding data i ⦃ b => Meaning.byte b = d[i.val]! ⦄ := by
  have hv := valued_write _ h
  have len := values_length (e encoding) d
  have back := read_back (e encoding) d i.val
  generalize values (e encoding) d = v at *
  have wide : width (e encoding) = 4 ∨ width (e encoding) = 5 := by
    cases encoding <;> simp [e, Meaning.encoding, width]
  have there : 8 * i.val / width (e encoding) + 1 < data.val.length := by
    rw [hv.1, len]; rcases wide with w | w <;> rw [w] <;> omega
  -- One letter.
  have one {c d : U8} {k : Nat} (hc : c = data.val[k]!) (hd : IsDigit (alphabet (e encoding)) c d)
      (lt : k < data.val.length) : d.val = v.getD k 0 := by
    have h := hv.2 k (by rw [← hv.1]; exact lt)
    rw [← hc] at h
    rcases hd with ⟨ -, none ⟩ | ⟨ lt, same ⟩
    · rw [← h.2, getElem!_pos (alphabet (e encoding)) _ h.1] at none
      exact absurd (List.getElem_mem _) none
    · rw [alphabet_length] at lt h
      exact alphabet_injective _ lt h.1 (same.trans h.2.symm)
  have value_lt (k : Nat) : v.getD k 0 < 2 ^ width (e encoding) := by
    by_cases h : k < v.length
    · rw [← alphabet_length]; exact (hv.2 k h).1
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.pow_pos (by decide)
  unfold core_rs.bbqr.data_byte
  step as ⟨ w, hw ⟩
  have small_i : 8 * i.val ≤ 4296 * 5 := by
    have h1 := hv.1
    rw [len] at h1
    rcases wide with w | w <;> rw [w] at h1 <;> omega
  step as ⟨ bit, h1 ⟩
  have pos : 0 < w.val := by omega
  step as ⟨ at', h2 ⟩
  have h2 : at'.val = 8 * i.val / width (e encoding) := by rw [h2, h1, hw]
  have in1 : at'.val < data.val.length := by omega
  step as ⟨ c1, hc1 ⟩
  step as ⟨ d1, hd1 ⟩
  simp only [lift, Std.bind_ok]
  step as ⟨ i3, h3 ⟩
  step as ⟨ c2, hc2 ⟩
  step as ⟨ d2, hd2 ⟩
  step as ⟨ i6, h6 ⟩
  have hc1 : c1 = data.val[at'.val]! := by rw [getElem!_pos data.val _ in1]; exact hc1
  have hc2 : c2 = data.val[at'.val + 1]! := by
    rw [getElem!_pos data.val _ (by omega), hc2]; simp [h3]
  have v1 := one hc1 hd1 in1
  have v2 := one hc2 hd2 (by omega)
  have third : (if i6 < data.len then (do
        let i8 ← Slice.index_usize data i6
        let i9 ← core_rs.bbqr.digit encoding i8
        ok (UScalar.cast .U32 i9)) else ok 0#u32) ⦃ x => x.val = v.getD (at'.val + 2) 0 ⦄ := by
    split
    · rename_i lt
      have lt : at'.val + 2 < data.val.length := by scalar_tac
      step as ⟨ c3, hc3 ⟩
      step as ⟨ d3, hd3 ⟩
      have hc3 : c3 = data.val[at'.val + 2]! := by
        rw [getElem!_pos data.val _ lt, hc3]; simp [h6]
      rw [← one hc3 hd3 lt]
      scalar_tac
    · rename_i ge
      have ge : data.val.length ≤ at'.val + 2 := by scalar_tac
      simp only [WP.spec_ok]
      rw [List.getD_eq_default _ _ (by rw [← hv.1]; exact ge)]; rfl
  step with third as ⟨ x3, v3 ⟩
  have e1 : (UScalar.cast UScalarTy.U32 d1).val = d1.val := by scalar_tac
  have e2 : (UScalar.cast UScalarTy.U32 d2).val = d2.val := by scalar_tac
  have lt1 := value_lt at'.val
  have lt2 := value_lt (at'.val + 1)
  have lt3 := value_lt (at'.val + 2)
  rw [byteFrom, ← h2, ← v1, ← v2, ← v3] at back
  rw [← v1] at lt1
  rw [← v2] at lt2
  rw [← v3] at lt3
  have : w.val < 32 := by omega
  step as ⟨ base, hbase, _ ⟩
  have target (r : Nat) (h : r = (d.getD i.val 0).toNat) (b : U8) (e : b.val = r) :
      Meaning.byte b = d[i.val]! := by
    apply UInt8.toNat_inj.mp
    rw [byte_toNat, e, h, List.getD_eq_getElem _ _ lt, getElem!_pos d _ lt]
  rw [hw] at hbase
  rcases wide with wide | wide
  all_goals
    rw [wide] at back lt1 lt2 lt3 hbase hw h2
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] at back lt1 lt2 lt3
    have hb : base.val = 2 ^ w.val := by
      rw [hbase, hw]; simp [U32.size, U32.numBits]
    rw [hw] at hb
    simp only [Nat.reducePow] at hb
    step as ⟨ y1, k1 ⟩
    step as ⟨ y2, k2 ⟩
    step as ⟨ y3, k3 ⟩
    step as ⟨ y4, k4 ⟩
    step as ⟨ y5, k5 ⟩
    step as ⟨ y6, k6 ⟩
    step as ⟨ y7, k7 ⟩
    step as ⟨ y8, k8 ⟩
    step as ⟨ y9, k9, _ ⟩
    refine target _ back _ ?_
    have mask : (y9 &&& 255#u32).val = y9.val % 256 := by
      show y9.val &&& 255 = _
      exact Nat.and_two_pow_sub_one_eq_mod y9.val 8
    have cast : (UScalar.cast UScalarTy.U8 (y9 &&& 255#u32)).val = (y9 &&& 255#u32).val := by
      have := Nat.mod_lt y9.val (show 0 < 256 by decide)
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rw [mask]; exact this)
    rw [cast, mask, k9, Nat.shiftRight_eq_div_pow, k4, k3, k2, k1, e1, e2, hb, k8, k6, k5, k7, h1, hw]

/-! ## The header -/

theorem two_digits_spec (high low : U8) :
    core_rs.bbqr.two_digits high low ⦃ n =>
      (n.val = 1296 ∧ ∀ k, k ≤ 1295 → base36 k ≠ [Meaning.byte high, Meaning.byte low]) ∨
      (n.val ≤ 1295 ∧ base36 n.val = [Meaning.byte high, Meaning.byte low]) ⦄ := by
  unfold core_rs.bbqr.two_digits
  step as ⟨ h, hh ⟩
  step as ⟨ l, hl ⟩
  have at_ (k : Nat) (lt : k < 36) : alphabet36[k]! ∈ alphabet36 := by
    rw [getElem!_pos alphabet36 k lt]; exact List.getElem_mem _
  have digits (k : Nat) : base36 k = [alphabet36[k / 36]!, alphabet36[k % 36]!] := rfl
  have max : (255#u8 : U8).val = 255 := rfl
  have many : core_rs.bbqr.MAX_PARTS.val = 1295 := by simp [core_rs.bbqr.MAX_PARTS]
  have letters : alphabet36.length = 36 := rfl
  split
  · rename_i none
    step as ⟨ n, hn ⟩
    refine .inl ⟨ by omega, fun k le same => ?_ ⟩
    rw [digits] at same
    simp only [List.cons.injEq, and_true] at same
    rcases hh with ⟨ -, no ⟩ | ⟨ lt, - ⟩
    · exact no (same.1 ▸ at_ _ (by omega))
    · rw [none] at lt; simp [core_rs.bbqr.NO_DIGIT, letters] at lt
  rename_i some_h
  split
  · rename_i none
    step as ⟨ n, hn ⟩
    refine .inl ⟨ by omega, fun k le same => ?_ ⟩
    rw [digits] at same
    simp only [List.cons.injEq, and_true] at same
    rcases hl with ⟨ -, no ⟩ | ⟨ lt, - ⟩
    · exact no (same.2 ▸ at_ _ (by omega))
    · rw [none] at lt; simp [core_rs.bbqr.NO_DIGIT, letters] at lt
  rename_i some_l
  have value {c d : U8} (h : IsDigit alphabet36 c d) (some : ¬ d = core_rs.bbqr.NO_DIGIT) :
      d.val < 36 ∧ alphabet36[d.val]! = Meaning.byte c := by
    rcases h with ⟨ h, - ⟩ | h
    · exact absurd (UScalar.eq_of_val_eq (by rw [h]; simp [core_rs.bbqr.NO_DIGIT])) some
    · exact h
  obtain ⟨ lt_h, is_h ⟩ := value hh some_h
  obtain ⟨ lt_l, is_l ⟩ := value hl some_l
  simp only [lift, Std.bind_ok]
  have c1 : (UScalar.cast UScalarTy.Usize h).val = h.val := by scalar_tac
  have c2 : (UScalar.cast UScalarTy.Usize l).val = l.val := by scalar_tac
  step as ⟨ i1, h1 ⟩
  step as ⟨ n, h2 ⟩
  refine .inr ⟨ by omega, ?_ ⟩
  rw [digits, show n.val / 36 = h.val by omega, show n.val % 36 = l.val by omega, is_h, is_l]

theorem base36_injective {a b : Nat} (ha : a ≤ 1295) (hb : b ≤ 1295) (h : base36 a = base36 b) :
    a = b := by
  have inj : ∀ x y : Fin 36, alphabet36[x.val]! = alphabet36[y.val]! → x = y := by decide +kernel
  have digits (k : Nat) : base36 k = [alphabet36[k / 36]!, alphabet36[k % 36]!] := rfl
  rw [digits, digits] at h
  simp only [List.cons.injEq, and_true] at h
  have h1 := congrArg Fin.val (inj ⟨ a / 36, by omega ⟩ ⟨ b / 36, by omega ⟩ h.1)
  have h2 := congrArg Fin.val (inj ⟨ a % 36, by omega ⟩ ⟨ b % 36, by omega ⟩ h.2)
  simp only at h1 h2
  omega

/-- The first eight letters of a part. -/
def headerText (encoding : Spec.Encoding) (total index : Nat) : List UInt8 :=
  ascii "B$" ++ encoding.letter ++ Spec.psbtType ++ base36 total ++ base36 index

theorem header_text (encoding : Spec.Encoding) (total index : Nat) : ∃ a b c d x,
    base36 total = [a, b] ∧ base36 index = [c, d] ∧ encoding.letter = [x] ∧
      headerText encoding total index = [66, 36, x, 80, a, b, c, d] := by
  cases encoding <;> exact ⟨ _, _, _, _, _, rfl, rfl, rfl, rfl ⟩

theorem read_encoding_spec (c : U8) :
    core_rs.bbqr.read_encoding c ⦃ o =>
      match o with
      | some encoding => (e encoding).letter = [Meaning.byte c]
      | none => ∀ encoding : Spec.Encoding, encoding.letter ≠ [Meaning.byte c] ⦄ := by
  unfold core_rs.bbqr.read_encoding
  split
  · simp only [WP.spec_ok]; rfl
  · simp only [WP.spec_ok]; rfl
  · simp only [WP.spec_ok]; rfl
  · rename_i h1 h2 h3
    simp only [WP.spec_ok]
    have no (k : U8) (h : c ≠ k) : Meaning.byte k ≠ Meaning.byte c := fun h' =>
      h (UScalar.eq_of_val_eq (by rw [← byte_toNat, ← h', byte_toNat]))
    intro encoding h
    cases encoding
    · exact no 72#u8 h1 (List.cons.inj h).1
    · exact no 50#u8 h2 (List.cons.inj h).1
    · exact no 90#u8 h3 (List.cons.inj h).1

theorem read_header_spec (text : Slice U8) :
    core_rs.bbqr.read_header text ⦃ r =>
      match r with
      | .Ok h => 8 ≤ text.val.length ∧ h.total.val ≤ 1295 ∧ h.index.val < h.total.val ∧
          (Meaning.bytes text.val).take 8 = headerText (e h.encoding) h.total.val h.index.val
      | .Err _ => ∀ encoding total index, total ≤ 1295 → index < total →
          (Meaning.bytes text.val).take 8 ≠ headerText encoding total index ⦄ := by
  unfold core_rs.bbqr.read_header
  have eight : core_rs.bbqr.HEADER.val = 8 := by simp [core_rs.bbqr.HEADER]
  dsimp only
  split
  · rename_i short
    simp only [WP.spec_ok]
    intro encoding total index _ _ h
    obtain ⟨ _, _, _, _, _, -, -, -, e ⟩ := header_text encoding total index
    have := congrArg List.length (h.trans e)
    simp only [List.length_take, bytes_length, List.length_cons, List.length_nil] at this
    scalar_tac
  rename_i long
  have long : 8 ≤ text.val.length := by scalar_tac
  have first : (Meaning.bytes text.val).take 8 =
      [Meaning.byte text.val[0], Meaning.byte text.val[1], Meaning.byte text.val[2],
        Meaning.byte text.val[3], Meaning.byte text.val[4], Meaning.byte text.val[5],
        Meaning.byte text.val[6], Meaning.byte text.val[7]] := by
    apply List.ext_getElem
    · simp [bytes_length, long]
    · intro k h1 h2
      simp only [List.length_cons, List.length_nil] at h2
      interval_cases k <;> simp [Meaning.bytes]
  rw [first]
  -- A letter that is not the right one.
  have other (l : List UInt8) (h : ∀ (encoding : Spec.Encoding) total index (a b c d x : UInt8), total ≤ 1295 → index < total →
      base36 total = [a, b] → base36 index = [c, d] → encoding.letter = [x] →
      l ≠ [66, 36, x, 80, a, b, c, d]) : ∀ encoding total index, total ≤ 1295 → index < total →
      l ≠ headerText encoding total index := by
    intro encoding total index h1 h2 same
    obtain ⟨ a, b, c, d, x, e1, e2, e3, e4 ⟩ := header_text encoding total index
    exact h encoding total index a b c d x h1 h2 e1 e2 e3 (same.trans e4)
  have byte_ne {c k : U8} (h : c ≠ k) : Meaning.byte c ≠ Meaning.byte k := fun h' =>
    h (UScalar.eq_of_val_eq (by rw [← byte_toNat, h', byte_toNat]))
  step as ⟨ c0, h0 ⟩
  split
  · rename_i no
    simp only [WP.spec_ok]
    refine other _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_
    simp only [List.cons.injEq] at h
    exact byte_ne (bne_iff_ne.mp no) (h0 ▸ h.1)
  rename_i is0
  step as ⟨ c1, h1 ⟩
  split
  · rename_i no
    simp only [WP.spec_ok]
    refine other _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_
    simp only [List.cons.injEq] at h
    exact byte_ne (bne_iff_ne.mp no) (h1 ▸ h.2.1)
  rename_i is1
  step as ⟨ c2, h2 ⟩
  step with read_encoding_spec c2 as ⟨ o, ho ⟩
  rcases o with _ | encoding
  · simp only [WP.spec_ok] at ho ⊢
    refine other _ fun encoding _ _ _ _ _ _ _ _ _ _ _ is h => ?_
    simp only [List.cons.injEq] at h
    exact ho encoding (by rw [is, h2, h.2.2.1])
  simp only at ho ⊢
  step as ⟨ c3, h3 ⟩
  split
  · rename_i no
    simp only [WP.spec_ok]
    refine other _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => ?_
    simp only [List.cons.injEq] at h
    exact byte_ne (bne_iff_ne.mp no) (h3 ▸ h.2.2.2.1)
  rename_i is3
  step as ⟨ c4, h4 ⟩
  step as ⟨ c5, h5 ⟩
  step with two_digits_spec c4 c5 as ⟨ total, ht ⟩
  step as ⟨ c6, h6 ⟩
  step as ⟨ c7, h7 ⟩
  step with two_digits_spec c6 c7 as ⟨ index, hi ⟩
  have many : core_rs.bbqr.MAX_PARTS.val = 1295 := by simp [core_rs.bbqr.MAX_PARTS]
  rw [h4, h5] at ht
  rw [h6, h7] at hi
  split
  · rename_i no
    simp only [WP.spec_ok]
    refine other _ fun _ k _ _ _ _ _ _ le _ is _ _ h => ?_
    simp only [List.cons.injEq] at h
    rcases ht with ⟨ -, ht ⟩ | ⟨ ht, - ⟩
    · exact ht k le (by rw [is, h.2.2.2.2.1, h.2.2.2.2.2.1])
    · scalar_tac
  rename_i total_le
  have total_le : total.val ≤ 1295 := by scalar_tac
  obtain ⟨ -, ht ⟩ := ht.resolve_left (fun h => by omega)
  split
  · rename_i no
    have no : total.val ≤ index.val := by scalar_tac
    simp only [WP.spec_ok]
    refine other _ fun _ k k' _ _ _ _ _ le lt is is' _ h => ?_
    simp only [List.cons.injEq] at h
    have same := base36_injective total_le le (ht.trans (by rw [is, h.2.2.2.2.1, h.2.2.2.2.2.1]))
    have same' : base36 k' = [Meaning.byte text.val[6], Meaning.byte text.val[7]] := by
      rw [is', h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
    rcases hi with ⟨ -, hi ⟩ | ⟨ hi, hi' ⟩
    · exact hi k' (by omega) same'
    · have := base36_injective hi (by omega) (hi'.trans same'.symm)
      omega
  · rename_i lt
    have lt : index.val < total.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨ long, total_le, lt, ?_ ⟩
    obtain ⟨ -, hi ⟩ := hi.resolve_left (fun h => by omega)
    simp only [headerText, ho, ht, hi, h2]
    have b0 : Meaning.byte text.val[0] = 66 := by rw [← h0, not_not.mp (fun h => is0 (bne_iff_ne.mpr h))]; rfl
    have b1 : Meaning.byte text.val[1] = 36 := by rw [← h1, not_not.mp (fun h => is1 (bne_iff_ne.mpr h))]; rfl
    have b3 : Meaning.byte text.val[3] = 80 := by rw [← h3, not_not.mp (fun h => is3 (bne_iff_ne.mpr h))]; rfl
    rw [b0, b1, b3]; rfl

end Proofs.Codes
