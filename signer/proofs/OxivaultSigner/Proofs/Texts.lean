import OxivaultSigner.Generated.Texts
import OxivaultSigner.Meaning.Curve
import OxivaultSigner.Meaning.Review
import OxivaultSigner.Proofs.Address
import OxivaultSigner.Spec.Texts

/-! # Numbers, amounts, paths and data as texts -/

open Aeneas Aeneas.Std Result
open core_rs.address (Text)

namespace Proofs

open Spec

/-! ## Digits -/

theorem digit_loop_spec (iter : core.ops.range.Range Usize) (rest : U64)
    (le : iter.start.val ≤ iter.end.val) :
    core_rs.texts.digit_loop iter rest ⦃ r =>
      r.val = rest.val / 10 ^ (iter.end.val - iter.start.val) ⦄ := by
  unfold core_rs.texts.digit_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ rest', h ⟩
    apply WP.spec_mono (digit_loop_spec iter' rest' (by rw [he, hs]; omega))
    intro r hr
    rw [hr, h, he, hs, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    congr 2
    omega
  · simp only [WP.spec_ok]
    simp [show iter.end.val - iter.start.val = 0 by omega]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem digit_spec (number : U64) (place : Usize) :
    core_rs.texts.digit number place ⦃ r =>
      Meaning.byte r = digit (number.val / 10 ^ place.val % 10) ⦄ := by
  unfold core_rs.texts.digit
  step with digit_loop_spec { start := 0#usize, «end» := place } number (by simp) as ⟨ rest, h1 ⟩
  step as ⟨ i, h2 ⟩
  have small : i.val < 10 := by omega
  have cast : (UScalar.cast .U8 i).val = i.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  simp only [lift, Std.bind_ok]
  step as ⟨ r, h3 ⟩
  apply UInt8.toNat_inj.mp
  rw [byte_toNat, h3, cast, h2, h1]
  simp only [digit, UInt8.toNat_ofNat']
  simp
  omega

/-- A number that needs `k + 1` digits is the same as its last `k + 1` digits. -/
theorem decimal_eq (k n : Nat) (lt : n < 10 ^ (k + 1)) (ge : k = 0 ∨ 10 ^ k ≤ n) :
    decimal n = lastDigits (k + 1) n := by
  induction k generalizing n with
  | zero =>
    have : n < 10 := by simpa using lt
    unfold decimal
    simp [this, lastDigits, Nat.mod_eq_of_lt this]
  | succ k ih =>
    have ge : 10 ^ (k + 1) ≤ n := by simpa using ge
    have ten : 10 ≤ n := le_trans (by rw [Nat.pow_succ]; have := Nat.pow_pos (n := k) (show 0 < 10 by decide); omega) ge
    unfold decimal
    rw [if_neg (by omega), ih (n / 10) (by rw [Nat.pow_succ] at lt; omega)
      (.inr (by rw [Nat.pow_succ] at ge; omega))]
    rfl

theorem digit_count_loop_spec (n : Nat) (count : Usize) (rest : U64) (small : n < 2 ^ 64)
    (h : rest.val = n / 10 ^ count.val) (pos : 1 ≤ count.val)
    (ge : count.val = 1 ∨ 10 ^ (count.val - 1) ≤ n) :
    core_rs.texts.digit_count_loop count rest ⦃ r =>
      decimal n = lastDigits r.val n ∧ r.val ≤ 20 ⦄ := by
  have most : count.val ≤ 20 := by
    rcases ge with e | ge
    · omega
    · by_contra more
      have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show 20 ≤ count.val - 1 by omega)
      have : (10 : Nat) ^ 20 > 2 ^ 64 := by decide
      omega
  have power := Nat.pow_pos (n := count.val) (show 0 < 10 by decide)
  unfold core_rs.texts.digit_count_loop
  split
  · rename_i more
    have more : 0 < rest.val := by scalar_tac
    step as ⟨ rest', h1 ⟩
    step as ⟨ count', h2 ⟩
    refine digit_count_loop_spec n count' rest' small ?_ (by omega) (.inr ?_)
    · rw [h1, h, h2, Nat.div_div_eq_div_mul, Nat.pow_succ]
    · rw [h2, Nat.add_sub_cancel]
      by_contra less
      rw [Nat.div_eq_of_lt (by omega)] at h
      omega
  · rename_i none
    have none : rest.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨ ?_, most ⟩
    obtain ⟨ k, hk ⟩ : ∃ k, count.val = k + 1 := ⟨ count.val - 1, by omega ⟩
    rw [hk] at h ge ⊢
    refine decimal_eq k n ?_ (by simpa using ge)
    rw [none] at h
    exact (Nat.div_eq_zero_iff_lt (by rw [← hk]; exact power)).mp h.symm
termination_by rest.val
decreasing_by scalar_tac

@[step]
theorem digit_count_spec (number : U64) :
    core_rs.texts.digit_count number ⦃ r =>
      decimal number.val = lastDigits r.val number.val ∧ r.val ≤ 20 ⦄ := by
  unfold core_rs.texts.digit_count
  step as ⟨ rest, h ⟩
  exact digit_count_loop_spec number.val 1#usize rest (by scalar_tac) (by simpa using h) (by simp)
    (by simp)

theorem lastDigits_length (count n : Nat) : (lastDigits count n).length = count := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih => simp [lastDigits, ih]

theorem push_digits_loop_spec (iter : core.ops.range.Range Usize) (text : Text) (number : U64)
    (count : Usize) (s : List UInt8) (last : iter.end = count) (le : iter.start.val ≤ count.val)
    (room : s.length + count.val ≤ 90)
    (h : Holds text (s ++ lastDigits iter.start.val
      (number.val / 10 ^ (count.val - iter.start.val)))) :
    core_rs.texts.push_digits_loop iter text number count ⦃ r =>
      Holds r (s ++ lastDigits count.val number.val) ⦄ := by
  unfold core_rs.texts.push_digits_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · have lt : iter.start.val < count.val := by rw [← last]; exact hlt
    simp only
    step as ⟨ i1, h1 ⟩
    step as ⟨ i2, h2 ⟩
    step as ⟨ d, h3 ⟩
    step with text_push_spec text d _ h (by simp [lastDigits_length]; omega) as ⟨ text', h4 ⟩
    refine push_digits_loop_spec iter' text' number count s (by rw [he, last]) (by omega) room ?_
    rw [hs, lastDigits, Nat.div_div_eq_div_mul, ← Nat.pow_succ,
      show (count.val - (iter.start.val + 1)).succ = count.val - iter.start.val by omega,
      ← List.append_assoc]
    rw [h3, show i2.val = count.val - (iter.start.val + 1) by scalar_tac] at h4
    exact h4
  · simp only [WP.spec_ok]
    rw [last] at hge
    have : iter.start.val = count.val := by omega
    simpa [this] using h
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem push_digits_spec (text : Text) (number : U64) (count : Usize) (s : List UInt8)
    (h : Holds text s) (room : s.length + count.val ≤ 90) :
    core_rs.texts.push_digits text number count ⦃ r =>
      Holds r (s ++ lastDigits count.val number.val) ⦄ :=
  push_digits_loop_spec { start := 0#usize, «end» := count } text number count s rfl (by simp) room
    (by simpa [lastDigits] using h)

theorem push_number_spec (text : Text) (number : U64) (s : List UInt8) (h : Holds text s)
    (room : s.length ≤ 70) :
    core_rs.texts.push_number text number ⦃ r => Holds r (s ++ decimal number.val) ⦄ := by
  unfold core_rs.texts.push_number
  step as ⟨ count, h1, h2 ⟩
  rw [h1]
  exact push_digits_spec text number count s h (by omega)

/-! ## Fixed words -/

theorem push_all_loop_spec (iter : core.slice.iter.Iter U8) (text : Text) (s : List UInt8)
    (h : Holds text s) (room : s.length + (iter.slice.val.drop iter.i).length ≤ 90) :
    core_rs.texts.push_all_loop iter text ⦃ r =>
      Holds r (s ++ Meaning.bytes (iter.slice.val.drop iter.i)) ⦄ := by
  unfold core_rs.texts.push_all_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, h1, h2 ⟩ | ⟨ hge, rfl ⟩
  · rw [List.drop_eq_getElem_cons hlt] at room ⊢
    rw [List.length_cons] at room
    simp only
    step with text_push_spec text _ s h (by omega) as ⟨ text', h' ⟩
    have := push_all_loop_spec iter' text' _ h' (by rw [h1, h2]; simp at room ⊢; omega)
    rw [h1, h2, List.append_assoc] at this
    exact this
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le hge]
    simpa [Meaning.bytes] using h
termination_by iter.slice.val.length - iter.i
decreasing_by rw [h1, h2]; omega

/-- `e` says which words they are. -/
theorem push_all_spec (text : Text) (letters : Slice U8) (s words : List UInt8) (h : Holds text s)
    (e : Meaning.bytes letters.val = words) (room : s.length + words.length ≤ 90) :
    core_rs.texts.push_all text letters ⦃ r => Holds r (s ++ words) ⦄ := by
  unfold core_rs.texts.push_all
  subst e
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  rw [bytes_length] at room
  exact push_all_loop_spec _ text s h (by simpa using room)

/-- The same, with what comes after it. -/
theorem then_words {α : Type} {text : Text} {letters : Slice U8} {s : List UInt8}
    (words : List UInt8) (h : Holds text s) (e : Meaning.bytes letters.val = words)
    (room : s.length + words.length ≤ 90) {next : Text → Result α} {P : α → Prop}
    (rest : ∀ r, Holds r (s ++ words) → next r ⦃ P ⦄) :
    (do let r ← core_rs.texts.push_all text letters; next r) ⦃ P ⦄ := by
  step with push_all_spec text letters s words h e room as ⟨ r, h' ⟩
  exact rest r h'

/-! ## Amounts and paths -/

theorem decimal_length (n : U64) : (decimal n.val).length ≤ 20 := by
  obtain ⟨ count, -, h1, h2 ⟩ := comes_back (digit_count_spec n)
  rw [h1, lastDigits_length]; exact h2

theorem amount_length (n : U64) : (amountText n.val).length ≤ 33 := by
  have : (decimal (n.val / 100000000)).length ≤ 20 := by
    have := decimal_length (UScalar.ofNatCore (n.val / 100000000) (by scalar_tac))
    simpa using this
  simp [amountText, lastDigits_length, ascii]
  omega

@[step]
theorem amount_text_spec (satoshis : U64) :
    core_rs.texts.amount_text satoshis ⦃ r => Holds r (amountText satoshis.val) ⦄ := by
  unfold core_rs.texts.amount_text
  step as ⟨ text, h0 ⟩
  have e : core_rs.texts.SATOSHIS.val = 100000000 := by simp [core_rs.texts.SATOSHIS]
  step with U64.div_spec satoshis (y := core_rs.texts.SATOSHIS) (by omega) as ⟨ i, h1 ⟩
  have len := decimal_length i
  step with push_number_spec text i [] h0 (by simp) as ⟨ text1, h2 ⟩
  step with text_push_spec text1 46#u8 _ h2 (by simp; omega) as ⟨ text2, h3 ⟩
  step with push_digits_spec text2 satoshis 8#usize _ h3 (by simp; omega) as ⟨ text3, h4 ⟩
  simp only [lift, Std.bind_ok]
  apply WP.spec_mono (push_all_spec text3 _ _ (ascii " BTC") h4 (by rfl)
    (by simp [lastDigits_length, ascii]; omega))
  intro r h
  rw [h1, e] at h
  have dot : [Meaning.byte 46#u8] = ascii "." := by rfl
  rw [List.nil_append, dot] at h
  exact h

theorem path_length (path : core_rs.derive.KeyPath) :
    (pathText (Meaning.path path)).length ≤ 53 := by
  have h1 := decimal_length (UScalar.cast .U64 path.account)
  have h2 := decimal_length (UScalar.cast .U64 path.index)
  rw [U32.cast_U64_val_eq] at h1 h2
  cases kind : path.taproot <;> cases change : path.change <;>
    simp [pathText, Meaning.path, change, kind, ascii] <;> omega

@[step]
theorem path_text_spec (path : core_rs.derive.KeyPath) :
    core_rs.texts.path_text path ⦃ r => Holds r (pathText (Meaning.path path)) ⦄ := by
  unfold core_rs.texts.path_text
  have l1 := decimal_length (UScalar.cast .U64 path.account)
  have l2 := decimal_length (UScalar.cast .U64 path.index)
  step as ⟨ text, h0 ⟩
  simp only [lift, Std.bind_ok]
  split <;> rename_i kind
  case' isTrue => refine then_words (ascii "m/86h/1h/") h0 (by rfl) (by simp [ascii]) fun text1 h1 => ?_
  case' isFalse => refine then_words (ascii "m/84h/1h/") h0 (by rfl) (by simp [ascii]) fun text1 h1 => ?_
  all_goals
    step with push_number_spec text1 _ _ h1 (by simp [ascii]) as ⟨ text2, h2 ⟩
    split
    · rename_i change
      refine then_words (ascii "h/1/") h2 (by rfl) (by simp [ascii]; simp at l1; omega)
        fun text3 h3 => ?_
      apply WP.spec_mono (push_number_spec text3 _ _ h3 (by simp [ascii]; simp at l1; omega))
      intro r h
      rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at h
      simpa [pathText, Meaning.path, change, kind, ascii] using h
    · rename_i change
      refine then_words (ascii "h/0/") h2 (by rfl) (by simp [ascii]; simp at l1; omega)
        fun text3 h3 => ?_
      apply WP.spec_mono (push_number_spec text3 _ _ h3 (by simp [ascii]; simp at l1; omega))
      intro r h
      rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at h
      simpa [pathText, Meaning.path, change, kind, ascii] using h

/-! ## Rows -/

theorem cut_length {α : Type} (size : Nat) (l : List α) :
    (cut size l).length = (l.length + size - 1) / size := by simp [cut]

theorem cut_get {α : Type} {size : Nat} {l : List α} {n : Nat} (h : n < (cut size l).length) :
    (cut size l).getD n [] = (l.drop (size * n)).take size := by
  rw [List.getD_eq_getElem _ _ h]
  simp [cut]

/-- A piece that is there starts inside the list. -/
theorem cut_inside {α : Type} {size : Nat} {l : List α} {n : Nat} (pos : 0 < size)
    (h : n < (cut size l).length) : size * n < l.length := by
  rw [cut_length, Nat.lt_div_iff_mul_lt pos] at h
  rw [Nat.mul_comm]; omega

@[step]
theorem piece_count_spec (length size : Usize) (pos : 0 < size.val) :
    core_rs.texts.piece_count length size ⦃ r =>
      r.val = (length.val + size.val - 1) / size.val ⦄ := by
  unfold core_rs.texts.piece_count
  have whole := Nat.div_add_mod length.val size.val
  have rest := Nat.mod_lt length.val pos
  have up (k : Nat) (h1 : size.val * k ≤ length.val + size.val - 1)
      (h2 : length.val + size.val - 1 < size.val * (k + 1)) :
      k = (length.val + size.val - 1) / size.val :=
    (Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact h1) (by rw [Nat.mul_comm]; exact h2)).symm
  step as ⟨ i, h1 ⟩
  split
  · rename_i zero
    have zero : i.val = 0 := by simp [zero]
    step as ⟨ q, h2 ⟩
    rw [h2]
    refine up _ (by omega) ?_
    rw [Nat.mul_add]; omega
  · rename_i some_left
    have some_left : i.val ≠ 0 := fun e => some_left (UScalar.eq_of_val_eq (by simpa using e))
    step as ⟨ q, h2 ⟩
    have small : q.val + 1 ≤ length.val := by
      rw [h2]
      have : length.val / size.val ≤ length.val := Nat.div_le_self _ _
      by_contra n
      have e : length.val / size.val = length.val := by omega
      rw [e] at whole
      have : length.val ≤ size.val * length.val := Nat.le_mul_of_pos_left _ pos
      omega
    step as ⟨ r, h3 ⟩
    rw [h3, h2]
    refine up _ ?_ ?_ <;> simp only [Nat.mul_add] <;> omega

theorem take_succ_byte {l : List UInt8} {i : Nat} (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]; rfl

theorem piece_loop_spec (iter : core.ops.range.Range Usize) (text : Slice U8) (start : Usize)
    (part : Text) (inside : start.val ≤ text.val.length) (size : iter.end.val ≤ 90)
    (le : iter.start.val ≤ iter.end.val)
    (h : Holds part (((Meaning.bytes text.val).drop start.val).take iter.start.val)) :
    core_rs.texts.piece_loop iter text start part ⦃ r =>
      Holds r (((Meaning.bytes text.val).drop start.val).take iter.end.val) ⦄ := by
  unfold core_rs.texts.piece_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ left, h1 ⟩
    have len : ((Meaning.bytes text.val).drop start.val).length = left.val := by
      simp [bytes_length, h1]
    split
    · rename_i more
      have more : iter.start.val < left.val := by scalar_tac
      step as ⟨ at', h2 ⟩
      step as ⟨ byte, h3 ⟩
      step with text_push_spec part byte _ h (by simp; omega) as ⟨ part', h4 ⟩
      rw [← he]
      refine piece_loop_spec iter' text start part' inside (by rw [he]; exact size)
        (by rw [he, hs]; omega) ?_
      rw [hs, take_succ_byte (by rw [len]; exact more)]
      have : ((Meaning.bytes text.val).drop start.val)[iter.start.val]'(by rw [len]; exact more) =
          Meaning.byte byte := by
        simp [Meaning.bytes, h3, h2]
      rw [this]; exact h4
    · rename_i none
      have none : left.val ≤ iter.start.val := by scalar_tac
      rw [← he]
      refine piece_loop_spec iter' text start part inside (by rw [he]; exact size)
        (by rw [he, hs]; omega) ?_
      rw [List.take_of_length_le (by omega)] at h ⊢
      exact h
  · simp only [WP.spec_ok]
    rwa [show iter.start.val = iter.end.val by omega] at h
termination_by iter.end.val - iter.start.val
decreasing_by all_goals (rw [he, hs]; omega)

theorem piece_spec (text : Slice U8) (size n : Usize) (s : List UInt8)
    (e : Meaning.bytes text.val = s) (pos : 0 < size.val) (small : size.val ≤ 90)
    (inside : n.val < (cut size.val s).length) :
    core_rs.texts.piece text size n ⦃ r => Holds r ((cut size.val s).getD n.val []) ⦄ := by
  unfold core_rs.texts.piece
  rw [cut_get inside]
  have := cut_inside pos inside
  subst e
  rw [bytes_length] at this
  step as ⟨ start, h1 ⟩
  step as ⟨ part, h2 ⟩
  rw [← h1]
  exact piece_loop_spec { start := 0#usize, «end» := size } text start part (by omega) small
    (by simp) (by simpa using h2)

theorem spaced_next (l : List UInt8) (x : UInt8) : spaced (l ++ [x]) =
    spaced l ++ (if 0 < l.length ∧ l.length % 4 = 0 then ascii " " else []) ++ [x] := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [spaced]
  | a :: b :: c :: d :: e :: rest =>
    have := spaced_next (e :: rest) x
    simp only [List.cons_append, spaced] at this ⊢
    rw [this]
    simp only [List.length_cons, List.append_assoc, List.cons_append]
    have : (0 < rest.length + 1 ∧ (rest.length + 1) % 4 = 0) ↔
      (0 < rest.length + 1 + 1 + 1 + 1 + 1 ∧ (rest.length + 1 + 1 + 1 + 1 + 1) % 4 = 0) := by omega
    simp only [this]

theorem spaced_length (l : List UInt8) : (spaced l).length ≤ l.length + l.length / 4 := by
  match l with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp [spaced]
  | a :: b :: c :: d :: e :: rest =>
    have := spaced_length (e :: rest)
    simp only [spaced, List.length_cons, List.length_append, List.cons_append] at this ⊢
    simp only [ascii]; simp; omega

theorem spaced_loop_spec (iter : core.ops.range.Range Usize) (text : Slice U8) (r : Text)
    (last : iter.end.val = text.val.length) (small : text.val.length ≤ 64)
    (le : iter.start.val ≤ iter.end.val)
    (h : Holds r (spaced ((Meaning.bytes text.val).take iter.start.val))) :
    core_rs.texts.spaced_loop iter text r ⦃ r => Holds r (spaced (Meaning.bytes text.val)) ⦄ := by
  unfold core_rs.texts.spaced_loop
  have len := bytes_length text.val
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    have at_start : ((Meaning.bytes text.val).take iter.start.val).length = iter.start.val := by
      simp [len]; omega
    have short := spaced_length ((Meaning.bytes text.val).take iter.start.val)
    rw [at_start] at short
    have gap : (if iter.start > 0#usize then (do
          let i1 ← iter.start % 4#usize
          let t ← if i1 = 0#usize then Text.push r 32#u8 else ok r
          ok (t, iter')) else ok (r, iter')) ⦃ r' iter1 => iter1 = iter' ∧
        Holds r' (spaced ((Meaning.bytes text.val).take iter.start.val) ++
          (if 0 < iter.start.val ∧ iter.start.val % 4 = 0 then ascii " " else [])) ⦄ := by
      split
      · rename_i pos
        have pos : 0 < iter.start.val := by scalar_tac
        step as ⟨ i1, h1 ⟩
        split
        · rename_i zero
          have zero : iter.start.val % 4 = 0 := by rw [← show i1.val = _ from h1, zero]; rfl
          step with text_push_spec r 32#u8 _ h (by omega) as ⟨ t, ht ⟩
          rw [if_pos ⟨ pos, zero ⟩]
          exact ht
        · rename_i other
          have other : ¬ iter.start.val % 4 = 0 := fun e =>
            other (UScalar.eq_of_val_eq (by rw [h1]; simpa using e))
          simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair]
          rw [if_neg (fun h => other h.2), List.append_nil]
          exact ⟨ trivial, h ⟩
      · rename_i zero
        have zero : ¬ 0 < iter.start.val := by scalar_tac
        simp only [WP.spec_ok, WP.uncurry'_pair]
        rw [if_neg (fun h => zero h.1), List.append_nil]
        exact ⟨ trivial, h ⟩
    step with gap as ⟨ r', iter1, e, h1 ⟩
    subst e
    step as ⟨ byte, h2 ⟩
    step with text_push_spec r' byte _ h1 (by
      rw [List.length_append]; split <;> simp [ascii] <;> omega) as ⟨ r'', h3 ⟩
    refine spaced_loop_spec iter1 text r'' (by rw [he]; exact last) small (by rw [he, hs]; omega) ?_
    rw [hs, take_succ_byte (by rw [len]; omega), spaced_next, at_start]
    have : (Meaning.bytes text.val)[iter.start.val]'(by rw [len]; omega) = Meaning.byte byte := by
      simp [Meaning.bytes, h2]
    rw [this]; exact h3
  · simp only [WP.spec_ok]
    rwa [List.take_of_length_le (by rw [len]; omega)] at h
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem spaced_spec (text : Slice U8) (s : List UInt8) (e : Meaning.bytes text.val = s)
    (small : s.length ≤ 64) :
    core_rs.texts.spaced text ⦃ r => Holds r (spaced s) ⦄ := by
  unfold core_rs.texts.spaced
  subst e
  step as ⟨ r, h ⟩
  exact spaced_loop_spec { start := 0#usize, «end» := text.len } text r (by simp)
    (by simpa [bytes_length] using small) (by simp) (by simpa [spaced] using h)

/-! ## Hexadecimal digits -/

theorem hex_digit_is (d : Usize) (h : d.val < 16) :
    Array.index_usize core_rs.texts.HEX d ⦃ c =>
      Meaning.byte c = (ascii "0123456789abcdef")[d.val]! ⦄ := by
  have e : Meaning.bytes core_rs.texts.HEX.val = ascii "0123456789abcdef" := by
    simp only [core_rs.texts.HEX, Array.make]; rfl
  step as ⟨ c, hc ⟩
  rw [← e, getElem!_pos _ _ (by rw [bytes_length]; simpa using h)]
  simp [Meaning.bytes, hc]

theorem hex_append (a b : List UInt8) : hex (a ++ b) = hex a ++ hex b := by simp [hex]

theorem hex_length (l : List UInt8) : (hex l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [← List.singleton_append, hex_append, List.length_append, ih]
    simp [hex]; omega

theorem hex_piece_loop_spec (iter : core.ops.range.Range Usize) (data : Slice U8) (start : Usize)
    (text : Text) (inside : start.val ≤ data.val.length) (last : iter.end.val = 8)
    (le : iter.start.val ≤ 8)
    (h : Holds text (hex (((Meaning.bytes data.val).drop start.val).take iter.start.val))) :
    core_rs.texts.hex_piece_loop iter data start text ⦃ r =>
      Holds r (hex (((Meaning.bytes data.val).drop start.val).take 8)) ⦄ := by
  unfold core_rs.texts.hex_piece_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ left, h1 ⟩
    have len : ((Meaning.bytes data.val).drop start.val).length = left.val := by
      simp [bytes_length, h1]
    split
    · rename_i more
      have more : iter.start.val < left.val := by scalar_tac
      have short : (hex (((Meaning.bytes data.val).drop start.val).take iter.start.val)).length
          ≤ 14 := by
        rw [hex_length, List.length_take]; omega
      step as ⟨ at', h2 ⟩
      step as ⟨ byte, h3 ⟩
      step as ⟨ high, h4, _ ⟩
      have high_is : high.val = byte.val / 16 := by rw [h4, Nat.shiftRight_eq_div_pow]
      have byte_small : byte.val < 256 := by scalar_tac
      simp only [lift, Std.bind_ok]
      have c1 : (UScalar.cast .Usize high).val = byte.val / 16 := by
        rw [← high_is]; scalar_tac
      step with hex_digit_is _ (by rw [c1]; omega) as ⟨ a, ha ⟩
      step with text_push_spec text a _ h (by omega) as ⟨ text1, h5 ⟩
      have low_is : (byte &&& 15#u8).val = byte.val % 16 := by
        show byte.val &&& 15 = _
        exact Nat.and_two_pow_sub_one_eq_mod byte.val 4
      have c2 : (UScalar.cast .Usize (byte &&& 15#u8)).val = byte.val % 16 := by
        rw [← low_is]; scalar_tac
      step with hex_digit_is _ (by rw [c2]; omega) as ⟨ b, hb ⟩
      step with text_push_spec text1 b _ h5 (by simp; omega) as ⟨ text2, h6 ⟩
      refine hex_piece_loop_spec iter' data start text2 inside (by rw [he]; exact last) (by omega) ?_
      rw [hs, take_succ_byte (by rw [len]; exact more), hex_append]
      have : ((Meaning.bytes data.val).drop start.val)[iter.start.val]'(by rw [len]; exact more) =
          Meaning.byte byte := by
        simp [Meaning.bytes, h3, h2]
      rw [this]
      rw [ha, hb, c1, c2, List.append_assoc] at h6
      exact h6
    · rename_i none
      have none : left.val ≤ iter.start.val := by scalar_tac
      refine hex_piece_loop_spec iter' data start text inside (by rw [he]; exact last) (by omega) ?_
      rw [List.take_of_length_le (by omega)] at h ⊢
      exact h
  · simp only [WP.spec_ok]
    rwa [show iter.start.val = 8 by omega] at h
termination_by iter.end.val - iter.start.val
decreasing_by all_goals (rw [he, hs]; omega)

theorem hex_piece_spec (data : Slice U8) (n : Usize)
    (inside : n.val < (cut 8 (Meaning.bytes data.val)).length) :
    core_rs.texts.hex_piece data n ⦃ r =>
      Holds r (hex ((cut 8 (Meaning.bytes data.val)).getD n.val [])) ⦄ := by
  unfold core_rs.texts.hex_piece
  rw [cut_get inside]
  have := cut_inside (by decide) inside
  rw [bytes_length] at this
  step as ⟨ start, h1 ⟩
  step as ⟨ text, h2 ⟩
  rw [← h1]
  exact hex_piece_loop_spec { start := 0#usize, «end» := 8#usize } data start text (by omega) rfl
    (by simp) (by simpa [hex] using h2)

end Proofs
