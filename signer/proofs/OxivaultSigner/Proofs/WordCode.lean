import OxivaultSigner.Generated.WordCode
import OxivaultSigner.Spec.SeedQr
import OxivaultSigner.Proofs.Dice

/-!
# Seed words in a QR code

Four digits are one number, and the numbers go through the same check as those of typed words.
-/

open Aeneas Aeneas.Std Result core_rs.word_code Spec.Bip39 Spec.SeedQr Proofs.Seed Proofs.Dice
open core.result.Result (Ok Err)

namespace Proofs.WordCode

/-- The number that some ASCII digits are. -/
def value (digits : List UInt8) : Nat := digits.foldl (fun n d => 10 * n + (d.toNat - 0x30)) 0

def IsDigit (d : UInt8) : Prop := 0x30 ≤ d.toNat ∧ d.toNat ≤ 0x39

theorem value_snoc (l : List UInt8) (d : UInt8) : value (l ++ [d]) = 10 * value l + (d.toNat - 0x30) := by
  simp [value]

theorem value_small (l : List UInt8) (h : ∀ d ∈ l, IsDigit d) : value l < 10 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [value]
  | append_singleton l d ih =>
    rw [value_snoc, List.length_append, List.length_singleton, pow_succ]
    have := ih fun x hx => h x (by simp [hx])
    have := h d (by simp)
    unfold IsDigit at this
    omega

theorem digit_toNat (d : Nat) (h : d < 10) : (UInt8.ofNat (0x30 + d)).toNat = 0x30 + d := by
  rw [UInt8.toNat_ofNat']; omega

/-- Four digits are written for a number exactly if they are digits with that value. -/
theorem fourDigits_iff (l : List UInt8) (four : l.length = 4) (n : Nat) (small : n < 10000) :
    l = fourDigits n ↔ (∀ d ∈ l, IsDigit d) ∧ value l = n := by
  constructor
  · rintro rfl
    have h1 := digit_toNat (n / 1000) (by omega)
    have h2 := digit_toNat (n / 100 % 10) (by omega)
    have h3 := digit_toNat (n / 10 % 10) (by omega)
    have h4 := digit_toNat (n % 10) (by omega)
    constructor
    · intro d hd
      simp only [fourDigits, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hd
      unfold IsDigit
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    · simp only [value, fourDigits, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, h1, h2,
        h3, h4]
      omega
  · rintro ⟨ digits, rfl ⟩
    obtain ⟨ a, b, c, d, rfl ⟩ : ∃ a b c d, l = [a, b, c, d] := by
      rcases l with - | ⟨ a, - | ⟨ b, - | ⟨ c, - | ⟨ d, - | ⟨ e, l ⟩ ⟩ ⟩ ⟩ ⟩ <;> simp at four
      exact ⟨ a, b, c, d, rfl ⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsDigit] at digits
    simp only [value, fourDigits, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      List.cons.injEq, and_true]
    refine ⟨ ?_, ?_, ?_, ?_ ⟩ <;> apply UInt8.toNat_inj.mp <;>
      (rw [digit_toNat _ (by omega)]; omega)

theorem fourDigits_length (n : Nat) : (fourDigits n).length = 4 := rfl

theorem text_length (ns : List Nat) : (ns.flatMap fourDigits).length = 4 * ns.length := by
  rw [List.length_flatMap]; simp [fourDigits_length, Nat.mul_comm]

theorem text_inj {ms ns : List Nat} (hm : ∀ n ∈ ms, n < 2048) (hn : ∀ n ∈ ns, n < 2048)
    (h : ms.flatMap fourDigits = ns.flatMap fourDigits) : ms = ns := by
  have len := congrArg List.length h
  rw [text_length, text_length] at len
  induction ms generalizing ns with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using len.symm)).symm
  | cons m ms ih =>
    rcases ns with - | ⟨ n, ns ⟩
    · simp at len
    · simp only [List.flatMap_cons] at h
      obtain ⟨ h1, h2 ⟩ := List.append_inj h rfl
      have hm' := hm m (by simp)
      have hn' := hn n (by simp)
      have a := ((fourDigits_iff _ rfl m (by omega)).mp rfl).2
      have b := ((fourDigits_iff _ rfl n (by omega)).mp rfl).2
      rw [ih (fun k hk => hm k (by simp [hk])) (fun k hk => hn k (by simp [hk])) h2
        (by simpa using len), ← a, h1, b]

/-! ## Reading -/

theorem four_digits_loop_spec (iter : core.ops.range.Range Usize) (code : Slice U8) (number : Usize)
    (start : Nat) (h_start : start ≤ iter.start.val) (progress : iter.start.val ≤ iter.end.val)
    (h_end : iter.end.val = start + 4) (room : iter.end.val ≤ code.val.length)
    (digits : ∀ d ∈ ((Meaning.bytes code.val).drop start).take (iter.start.val - start), IsDigit d)
    (h_number : number.val =
      value (((Meaning.bytes code.val).drop start).take (iter.start.val - start))) :
    four_digits_loop iter code number ⦃ answer =>
      match answer with
      | some n => n.val < 2048 ∧ ((Meaning.bytes code.val).drop start).take 4 = fourDigits n.val
      | none => ∀ n < 2048, ((Meaning.bytes code.val).drop start).take 4 ≠ fourDigits n ⦄ := by
  have bound := value_small _ digits
  have taken : (((Meaning.bytes code.val).drop start).take (iter.start.val - start)).length =
      iter.start.val - start := by simp [Meaning.bytes]; omega
  have four : (((Meaning.bytes code.val).drop start).take 4).length = 4 := by
    simp [Meaning.bytes]; omega
  rw [taken, ← h_number] at bound
  unfold four_digits_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ byte, h_byte ⟩
    have next : ((Meaning.bytes code.val).drop start).take (iter.start.val + 1 - start) =
        ((Meaning.bytes code.val).drop start).take (iter.start.val - start) ++ [Meaning.byte byte] := by
      rw [show iter.start.val + 1 - start = iter.start.val - start + 1 by omega,
        List.take_succ_eq_append_getElem (by simp [Meaning.bytes]; omega)]
      simp [Meaning.bytes, h_byte, show start + (iter.start.val - start) = iter.start.val by omega]
    have b : (Meaning.byte byte).toNat = byte.val := by simp [Meaning.byte]
    have member : Meaning.byte byte ∈ ((Meaning.bytes code.val).drop start).take 4 := by
      have : Meaning.byte byte ∈
          ((Meaning.bytes code.val).drop start).take (iter.start.val + 1 - start) := by rw [next]; simp
      exact List.take_subset_take_left _ (by omega) this
    have other (bad : ¬ IsDigit (Meaning.byte byte)) :
        ∀ n < 2048, ((Meaning.bytes code.val).drop start).take 4 ≠ fourDigits n := fun n hn e =>
      bad (((fourDigits_iff _ four n (by omega)).mp e).1 _ member)
    split
    · rename_i low
      have low : byte.val < 48 := by simpa using low
      simp only [WP.spec_ok]
      exact other (by unfold IsDigit; omega)
    · rename_i low
      have low : 48 ≤ byte.val := by simpa using low
      split
      · rename_i high
        have high : 57 < byte.val := by simpa using high
        simp only [WP.spec_ok]
        exact other (by unfold IsDigit; omega)
      · rename_i high
        have high : byte.val ≤ 57 := by simpa using high
        have power : 10 ^ (iter.start.val - start) ≤ 10 ^ 3 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        step as ⟨ tens, h_tens ⟩
        step as ⟨ digit, h_digit ⟩
        simp only [lift, Std.bind_ok]
        have cast : (UScalar.cast .Usize digit).val = digit.val := by
          rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
          rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
        step as ⟨ number1, h_number1 ⟩
        have he' := congrArg (fun n : Usize => n.val) he
        apply four_digits_loop_spec iter' code number1 start (by omega) (by omega) (by omega) (by omega)
        · rw [hs, next]
          intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact digits d hd
          · rw [List.mem_singleton.mp hd]; unfold IsDigit; omega
        · rw [hs, next, value_snoc, ← h_number, h_number1, cast, h_tens, h_digit, b]
  · have ended : iter.start.val - start = 4 := by omega
    rw [ended] at digits h_number
    simp only
    split
    · rename_i small
      have small : number.val < 2048 := by simpa using small
      simp only [WP.spec_ok]
      exact ⟨ small, (fourDigits_iff _ four _ (by omega)).mpr ⟨ digits, h_number.symm ⟩ ⟩
    · rename_i large
      have large : 2048 ≤ number.val := by simpa using large
      simp only [WP.spec_ok]
      intro n hn e
      have := ((fourDigits_iff _ four n (by omega)).mp e).2
      omega
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem four_digits_spec (code : Slice U8) (start : Usize) (room : start.val + 4 ≤ code.val.length) :
    four_digits code start ⦃ answer =>
      match answer with
      | some n => n.val < 2048 ∧
          ((Meaning.bytes code.val).drop start.val).take 4 = fourDigits n.val
      | none => ∀ n < 2048, ((Meaning.bytes code.val).drop start.val).take 4 ≠ fourDigits n ⦄ := by
  unfold four_digits
  step as ⟨ finish, h_finish ⟩
  exact four_digits_loop_spec _ code 0#usize start.val (by simp) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp) (by simp [value])

theorem read_numbers_loop_spec (iter : core.ops.range.Range Usize) (code : Slice U8)
    (reading : core_rs.words.Reading) (ns : List Nat) (holds : Holds reading ns)
    (here : iter.start.val = ns.length) (progress : iter.start.val ≤ iter.end.val)
    (h_end : 4 * iter.end.val = code.val.length) (most : iter.end.val ≤ 24)
    (read : (Meaning.bytes code.val).take (4 * ns.length) = ns.flatMap fourDigits) :
    read_numbers_loop iter code reading ⦃ answer =>
      match answer with
      | .Ok r => ∃ ms, Holds r ms ∧ Meaning.bytes code.val = ms.flatMap fourDigits
      | .Err _ => ∀ ms : List Nat, (∀ n ∈ ms, n < 2048) → Meaning.bytes code.val ≠ ms.flatMap fourDigits ⦄ := by
  have length : (Meaning.bytes code.val).length = code.val.length := by simp [Meaning.bytes]
  unfold read_numbers_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ start, h_start ⟩
    step with four_digits_spec code start (by omega) as ⟨ o, h ⟩
    rcases o with - | number
    · simp only [WP.spec_ok]
      intro ms small e
      have len := congrArg List.length e
      rw [length, text_length] at len
      have inside : ns.length < ms.length := by omega
      refine h ms[ns.length] (small _ (List.getElem_mem _)) ?_
      have cut : ms = ms.take ns.length ++ ms[ns.length] :: ms.drop (ns.length + 1) := by
        rw [← List.drop_eq_getElem_cons inside, List.take_append_drop]
      have front : (ms.take ns.length).length = ns.length := by simp; omega
      rw [e]
      conv_lhs => rw [cut]
      rw [List.flatMap_append, List.flatMap_cons, h_start, here,
        List.drop_left' (by rw [text_length, front]), List.take_left' (fourDigits_length _)]
    · obtain ⟨ small, digits ⟩ := h
      simp only
      step with add_spec reading ns number holds small (by omega) as ⟨ reading1, holds1, h_word ⟩
      have he' := congrArg (fun n : Usize => n.val) he
      apply read_numbers_loop_spec iter' code reading1 _ holds1 (by simp; omega) (by omega) (by omega)
        (by omega)
      rw [List.length_append, List.length_singleton, Nat.mul_add, List.take_add, read, ← here, ← h_start,
        digits, List.flatMap_append, List.flatMap_singleton]
  · simp only [WP.spec_ok]
    exact ⟨ ns, holds, by rw [← read, List.take_of_length_le (by omega)] ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem read_numbers_spec (code : Slice U8) (h : code.val.length = 48 ∨ code.val.length = 96) :
    read_numbers code ⦃ answer =>
      match answer with
      | .Ok r => ∃ ms, Holds r ms ∧ Meaning.bytes code.val = ms.flatMap fourDigits
      | .Err _ => ∀ ms : List Nat, (∀ n ∈ ms, n < 2048) →
          Meaning.bytes code.val ≠ ms.flatMap fourDigits ⦄ := by
  unfold read_numbers core_rs.words.Reading.new
  simp only [Std.bind_ok]
  step as ⟨ count, h_count ⟩
  have length : Slice.length code = code.val.length := rfl
  simp only [Slice.len_val, length] at h_count
  exact read_numbers_loop_spec _ code _ [] holds_none (by simp) (by simp) (by simp; omega)
    (by simp; omega) (by simp)

/-- The entropy of a Standard SeedQR has 16 or 32 bytes if the code has 48 or 96 digits. -/
theorem standard_length {entropy : List UInt8} (size : Size entropy) :
    (standard entropy).length = 3 * entropy.length := by
  obtain ⟨ k, -, -, h, len, - ⟩ := numbers_spec size
  rw [standard, text_length, len, h]; omega

theorem size_of {entropy : List UInt8} (h : entropy.length = 16 ∨ entropy.length = 32) :
    Size entropy := by
  simp only [Size, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- A code has one meaning. -/
theorem one_entropy {code e1 e2 : List UInt8} (h1 : IsCode code e1) (h2 : IsCode code e2) : e1 = e2 := by
  obtain ⟨ l1, h1 ⟩ := h1
  obtain ⟨ l2, h2 ⟩ := h2
  have s1 := standard_length (size_of l1)
  have s2 := standard_length (size_of l2)
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · obtain ⟨ k1, h4, h8, n1, -, small1, b1, - ⟩ := numbers_spec (size_of l1)
    obtain ⟨ k2, h4', h8', n2, -, small2, b2, - ⟩ := numbers_spec (size_of l2)
    have same := text_inj small1 small2 h2
    have lengths := congrArg List.length h2
    rw [s1, s2] at lengths
    rw [same, b2] at b1
    exact bitsOfBytes_inj _ _
      (List.append_inj b1 (by rw [bitsOfBytes_length, bitsOfBytes_length]; omega)).1.symm
  · have := congrArg List.length h2; omega
  · have := congrArg List.length h2; omega
  · exact h2

@[step]
theorem words_from_code_spec (code : Slice U8) (space : Array U64 24#usize) :
    words_from_code code space ⦃ answer out =>
      match answer with
      | .Ok count => ∃ entropy, IsCode (Meaning.bytes code.val) entropy ∧
          count.val = (numbers entropy).length ∧ count.val ≤ 24 ∧ Spells out entropy
      | .Err _ => ¬ ∃ entropy, IsCode (Meaning.bytes code.val) entropy ⦄ := by
  have length : (Meaning.bytes code.val).length = code.val.length := by simp [Meaning.bytes]
  have same : Slice.length code = code.val.length := rfl
  unfold words_from_code
  simp only [Slice.len_val, same]
  split
  iterate 2
    · rename_i h
      have h : code.val.length = 16 ∨ code.val.length = 32 := by omega
      step with words_of_spec code _ h rfl as ⟨ count, out, h1, h2, h3 ⟩
      exact ⟨ _, ⟨ by rwa [length], .inr rfl ⟩, h1, h2, h3 ⟩
  iterate 2
    · rename_i h
      have h : code.val.length = 48 ∨ code.val.length = 96 := by omega
      step with read_numbers_spec code h as ⟨ answer, read ⟩
      rcases answer with reading | err
      swap
      · question_mark
        simp only [WP.uncurry'_pair]
        rintro ⟨ entropy, sizes, e | rfl ⟩
        · obtain ⟨ -, -, -, -, -, small, - ⟩ := numbers_spec (size_of sizes)
          exact read _ small e
        · omega
      question_mark
      obtain ⟨ ms, holds, digits ⟩ := read
      step with check_end_spec reading ms holds as ⟨ answer, checked ⟩
      rcases answer with u | err
      swap
      · question_mark
        simp only [WP.uncurry'_pair]
        rintro ⟨ entropy, sizes, e | rfl ⟩
        · obtain ⟨ -, -, -, -, -, small, - ⟩ := numbers_spec (size_of sizes)
          exact checked ⟨ entropy, size_of sizes, text_inj small holds.small (e.symm.trans digits) ⟩
        · omega
      question_mark
      obtain ⟨ size, rfl ⟩ := checked
      have bound : reading.filled.val ≤ 32 := by
        have some_bit := holds.some_bit (by
          intro none
          have := congrArg List.length digits
          rw [length, none] at this
          simp only [List.flatMap_nil, List.length_nil] at this
          omega)
        have := holds.count
        have := holds.most
        omega
      step as ⟨ front, h_front ⟩
      have front_is : front.val = reading.entropy.val.take reading.filled.val := by
        rw [h_front]; simp [List.slice]
      rw [← front_is] at size digits
      have len := standard_length size
      rw [standard, ← digits, length] at len
      have sizes : (Meaning.bytes front.val).length = 16 ∨ (Meaning.bytes front.val).length = 32 := by
        omega
      step with words_of_spec front _ (by simpa [Meaning.bytes] using sizes) rfl as
        ⟨ count, out, h1, h2, h3 ⟩
      exact ⟨ _, ⟨ sizes, .inl digits ⟩, h1, h2, h3 ⟩
  · rename_i h16 h32 h48 h96
    have other : code.val.length ≠ 16 ∧ code.val.length ≠ 32 ∧ code.val.length ≠ 48 ∧
      code.val.length ≠ 96 := ⟨ h16, h32, h48, h96 ⟩
    simp only [WP.spec_ok, WP.uncurry'_pair]
    rintro ⟨ entropy, sizes, e | rfl ⟩
    · have := standard_length (size_of sizes)
      rw [← e, length] at this
      omega
    · omega

/-! ## Writing -/

/-- These are the packed words with these numbers. -/
def Packs (words : List U64) (ns : List Nat) : Prop :=
  (∀ n ∈ ns, n < 2048) ∧ words.map (·.val) = ns.map fun n => pack wordList[n]!

theorem packs_inj {words : List U64} {ms ns : List Nat} (h : Packs words ms) (h' : Packs words ns) :
    ms = ns := by
  obtain ⟨ small, e ⟩ := h
  obtain ⟨ small', e' ⟩ := h'
  rw [e] at e'
  have len := congrArg List.length e'
  simp only [List.length_map] at len
  apply List.ext_getElem len
  intro i hi hi'
  have same := List.getElem_of_eq e' (i := i) (by simpa using hi)
  simp only [List.getElem_map] at same
  have m := small _ (List.getElem_mem hi)
  have n := small' _ (List.getElem_mem hi')
  exact word_inj m n (pack_inj _ _ (word_shape _ (word_mem m)).1 (word_shape _ (word_mem n)).1 same)

theorem packs_of {words : Array U64 24#usize} {entropy : List UInt8} (spells : Spells words entropy)
    (room : (numbers entropy).length ≤ 24) :
    Packs (words.val.take (numbers entropy).length) (numbers entropy) := by
  refine ⟨ fun n => number_small, ?_ ⟩
  apply List.ext_getElem (by simpa using room)
  intro i hi hi'
  have before : i < (numbers entropy).length := by simpa using hi'
  simp only [List.getElem_map, List.getElem_take]
  rw [spells i (by simp; omega), if_pos before, getElem!_pos (numbers entropy) i before]

theorem spells_inj {a b : Array U64 24#usize} {entropy : List UInt8} (ha : Spells a entropy)
    (hb : Spells b entropy) : a = b := by
  apply (Array.eq_iff a b).mpr
  apply List.ext_getElem (by simp)
  intro i hi hi'
  exact UScalar.eq_of_val_eq ((ha i hi).trans (hb i hi').symm)

theorem code_from_words_loop_spec (iter : core.ops.range.Range Usize) (words : Slice U64)
    (code : Array U8 96#usize) (ns : List Nat) (done : Packs (words.val.take iter.start.val) ns)
    (progress : iter.start.val ≤ iter.end.val) (h_end : iter.end.val = words.val.length)
    (most : words.val.length ≤ 24)
    (written : (Meaning.bytes code.val).take (4 * iter.start.val) = ns.flatMap fourDigits) :
    code_from_words_loop iter words code ⦃ answer out =>
      match answer with
      | .Ok n => ∃ ns, Packs words.val ns ∧ n.val = 4 * words.val.length ∧
          (Meaning.bytes out.val).take n.val = ns.flatMap fourDigits
      | .Err _ => ∀ ns, ¬ Packs words.val ns ⦄ := by
  unfold code_from_words_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ word, h_word ⟩
    step as ⟨ o, found ⟩
    rcases o with - | number
    · simp only [WP.spec_ok, WP.uncurry'_pair]
      rintro ms ⟨ small, e ⟩
      have len := congrArg List.length e
      simp only [List.length_map] at len
      have inside : iter.start.val < ms.length := by omega
      refine found ms[iter.start.val] (small _ (List.getElem_mem _)) ?_
      have := List.getElem_of_eq e (i := iter.start.val) (by simp; omega)
      simpa [h_word] using this
    · obtain ⟨ small, is_word ⟩ := found
      simp only [lift, Std.bind_ok]
      have digit (x : Usize) (b : U8) (hx : x.val < 10) (hb : b.val = 48 + (UScalar.cast .U8 x).val) :
          Meaning.byte b = UInt8.ofNat (0x30 + x.val) := by
        apply UInt8.toNat_inj.mp
        rw [digit_toNat _ hx]
        have : (UScalar.cast .U8 x).val = x.val := by
          rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]
        simp [Meaning.byte, hb, this]
      have cast (x : Usize) (hx : x.val < 10) : (UScalar.cast .U8 x).val < 10 := by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)]; exact hx
      step as ⟨ d1, h1 ⟩
      have b1 := cast d1 (by omega)
      step as ⟨ a1, e1 ⟩
      step as ⟨ at1, p1 ⟩
      step as ⟨ code1, c1 ⟩
      step as ⟨ q2, hq2 ⟩
      step as ⟨ d2, h2 ⟩
      have b2 := cast d2 (by omega)
      step as ⟨ a2, e2 ⟩
      step as ⟨ at2, p2 ⟩
      step as ⟨ code2, c2 ⟩
      step as ⟨ q3, hq3 ⟩
      step as ⟨ d3, h3 ⟩
      have b3 := cast d3 (by omega)
      step as ⟨ a3, e3 ⟩
      step as ⟨ at3, p3 ⟩
      step as ⟨ code3, c3 ⟩
      step as ⟨ d4, h4 ⟩
      have b4 := cast d4 (by omega)
      step as ⟨ a4, e4 ⟩
      step as ⟨ at4, p4 ⟩
      step as ⟨ code4, c4 ⟩
      have he' := congrArg (fun n : Usize => n.val) he
      apply code_from_words_loop_spec iter' words code4 (ns ++ [number.val]) ?_ (by omega) (by omega) most
      · have four : (Meaning.bytes code4.val).take (4 * iter.start.val + 4) =
            (Meaning.bytes code.val).take (4 * iter.start.val) ++ fourDigits number.val := by
          simp only [Meaning.bytes, ← List.map_take]
          rw [show 4 * iter.start.val + 4 = at4.val + 1 by omega, c4, Array.set_val_eq,
            take_set_succ _ _ _ (by simp; omega), show at4.val = at3.val + 1 by omega, c3,
            Array.set_val_eq, take_set_succ _ _ _ (by simp; omega), show at3.val = at2.val + 1 by omega,
            c2, Array.set_val_eq, take_set_succ _ _ _ (by simp; omega),
            show at2.val = at1.val + 1 by omega, c1, Array.set_val_eq,
            take_set_succ _ _ _ (by simp; omega), p1]
          simp [fourDigits, digit d1 a1 (by omega) e1, digit d2 a2 (by omega) e2,
            digit d3 a3 (by omega) e3, digit d4 a4 (by omega) e4, h1, h2, h3, h4, hq2, hq3]
        rw [hs, Nat.mul_add, four, written, List.flatMap_append, List.flatMap_singleton]
      · obtain ⟨ all, e ⟩ := done
        rw [hs]
        refine ⟨ ?_, ?_ ⟩
        · intro n hn
          rcases List.mem_append.mp hn with hn | hn
          · exact all n hn
          · rw [List.mem_singleton.mp hn]; exact small
        · rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_append, e, ← h_word]
          simp [is_word]
  · have ended : iter.start.val = words.val.length := by omega
    rw [ended, List.take_length] at done
    step as ⟨ n, hn ⟩
    have hn : n.val = 4 * words.val.length := by simpa using hn
    exact ⟨ ns, done, hn, by rw [hn, ← ended, written] ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem code_from_words_spec (words : Slice U64) (code : Array U8 96#usize) :
    code_from_words words code ⦃ answer out =>
      match answer with
      | .Ok n => ∃ ns, Packs words.val ns ∧ n.val = 4 * words.val.length ∧
          (Meaning.bytes out.val).take n.val = ns.flatMap fourDigits
      | .Err _ => words.val.length ≤ 24 → ∀ ns, ¬ Packs words.val ns ⦄ := by
  unfold code_from_words
  simp only
  split
  · rename_i many
    have many : 24 < words.val.length := by simpa using many
    simp only [WP.spec_ok, WP.uncurry'_pair]
    omega
  · rename_i few
    have few : words.val.length ≤ 24 := by simpa using few
    apply WP.spec_mono (code_from_words_loop_spec _ words code [] ⟨ by simp, by simp ⟩ (by simp) (by simp)
      few (by simp))
    rintro ⟨ answer | err, out ⟩ h
    · exact h
    · exact fun _ => h

end Proofs.WordCode
