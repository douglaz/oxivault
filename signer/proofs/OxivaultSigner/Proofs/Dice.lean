import OxivaultSigner.Generated.Dice
import OxivaultSigner.Spec.Dice
import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Meaning.Dice

/-!
# Wallet words from dice

First check the length and the digits, then test the two conditions that call for fresh throws.
For accepted throws, the hash gives the entropy. Its bits and the checksum are read in groups
of eleven, and each group selects one packed word from the English list.
-/

open Aeneas Aeneas.Std Result core_rs.dice
open core.result.Result (Ok Err)

namespace Proofs.Dice

def size : DiceLength → Spec.Dice.Length
  | .Twelve => .twelve
  | .TwentyFour => .twentyFour

def refusal : DiceRefusal → Spec.Dice.Refusal
  | .TooFew => .tooFew
  | .TooMany => .tooMany
  | .InvalidThrow => .invalidThrow
  | .BadDice => .badDice

@[step]
theorem minimum_spec (length : DiceLength) :
    length.minimum ⦃ n => n.val = (size length).minimum ⦄ := by
  cases length <;> simp [DiceLength.minimum, WP.spec_ok, size, Spec.Dice.Length.minimum]

private theorem byte_eq (a b : U8) : Meaning.byte a = Meaning.byte b ↔ a = b := by
  simp [Meaning.byte, UScalar.eq_equiv_bv_eq]

private theorem byte_val (a : U8) : (Meaning.byte a).toNat = a.val := by
  simp [Meaning.byte]

private theorem range_more (start finish : Nat) (h : start < finish) :
    List.range' start (finish - start) = start :: List.range' (start + 1) (finish - (start + 1)) := by
  rw [show finish - start = (finish - (start + 1)) + 1 by omega, List.range'_succ]

/-! ## Checks on the throws -/

private theorem count_loop_spec (iter : core.slice.iter.Iter U8) (face : U8) (count : Usize)
    (room : count.val + (iter.slice.val.drop iter.i).length ≤ 256) :
    count_face_loop iter face count ⦃ n =>
      n.val = count.val + (Meaning.bytes (iter.slice.val.drop iter.i)).count (Meaning.byte face) ⦄ := by
  unfold count_face_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ h, rfl, hs, hn ⟩ | ⟨ h, rfl ⟩
  · simp only
    have dropped := List.drop_eq_getElem_cons h
    simp only [dropped, List.length_cons] at room
    simp only [lift, Std.bind_ok]
    have cap : count.val + (UScalar.cast_fromBool .Usize
        (decide (iter.slice.val[iter.i] = face))).val ≤ Usize.max := by
      have := UScalar.cast_fromBool_bound_eq .Usize (decide (iter.slice.val[iter.i] = face))
      scalar_tac
    step with Usize.add_spec cap as ⟨ next, hnext ⟩
    have next_value : next.val = count.val + (decide (iter.slice.val[iter.i] = face)).toNat := by
      simpa [UScalar.cast_fromBool_val_eq] using hnext
    have room' : next.val + (iter'.slice.val.drop iter'.i).length ≤ 256 := by
      rw [hs, hn, next_value]
      have := (decide (iter.slice.val[iter.i] = face)).toNat_lt
      omega
    refine WP.spec_mono (count_loop_spec iter' face next room') ?_
    intro n hcount
    rw [hcount, hs, hn, next_value, dropped]
    by_cases equal : iter.slice.val[iter.i] = face
    · simp [Meaning.bytes, equal, Nat.add_assoc, Nat.add_comm 1]
    · have unequal : Meaning.byte iter.slice.val[iter.i] ≠ Meaning.byte face :=
        fun e => equal ((byte_eq _ _).mp e)
      simp only [Meaning.bytes, List.map_cons, List.count_cons, unequal, equal,
        decide_false, Bool.toNat_false, Nat.add_zero, beq_iff_eq, ite_false]
  · simp [WP.spec_ok, List.drop_eq_nil_of_le h, Meaning.bytes]
termination_by iter.slice.val.length - iter.i
decreasing_by rw [hs, hn]; omega

@[step]
theorem count_face_spec (rolls : Slice U8) (face : U8) (room : rolls.val.length ≤ 256) :
    count_face rolls face ⦃ n =>
      n.val = (Meaning.bytes rolls.val).count (Meaning.byte face) ∧ n.val ≤ rolls.val.length ⦄ := by
  unfold count_face
  step as ⟨ iter, hs, hi ⟩
  have n := count_loop_spec iter face 0#usize (by simpa [hs, hi] using room)
  apply WP.spec_mono n
  intro value h
  simp only [hs, hi, List.drop_zero, UScalar.ofNatCore_val_eq, Nat.zero_add] at h
  exact ⟨ h, by rw [h]; simpa [Meaning.bytes] using (@List.count_le_length UInt8 _ (Meaning.byte face) (Meaning.bytes rolls.val)) ⟩

private theorem repeats_loop_spec (iter : core.ops.range.Range Usize) (rolls : Slice U8)
    (period : Usize) (same : Bool) (h_end : iter.end.val = rolls.val.length)
    (h_start : period.val ≤ iter.start.val) :
    repeats_loop iter rolls period same ⦃ b => b = (same &&
      (List.range' iter.start.val (iter.end.val - iter.start.val)).all
        (fun i => (Meaning.bytes rolls.val)[i]! == (Meaning.bytes rolls.val)[i - period.val]!)) ⦄ := by
  unfold repeats_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ a, ha ⟩
    step as ⟨ j, hj ⟩
    step as ⟨ b, hb ⟩
    have e : (decide (a = b)) =
        ((Meaning.bytes rolls.val)[iter.start.val]! ==
          (Meaning.bytes rolls.val)[iter.start.val - period.val]!) := by
      have ha' : iter.start.val < rolls.val.length := by omega
      have hb' : iter.start.val - period.val < rolls.val.length := by omega
      rw [ha, hb]
      have jval : j.val < rolls.val.length := by omega
      apply Bool.eq_iff_iff.mpr
      simp [Meaning.bytes, ← hj, List.getElem?_eq_getElem ha', List.getElem?_eq_getElem jval, byte_eq]
    apply WP.spec_mono (repeats_loop_spec iter' rolls period _ (by rw [he, h_end]) (by omega))
    intro value hv
    simpa [hv, hs, he, e, range_more _ _ hlt, Bool.and_assoc]
  · simp [WP.spec_ok, show iter.end.val - iter.start.val = 0 by omega]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem repeats_spec (rolls : Slice U8) (period : Usize) :
    repeats rolls period ⦃ b => b = Spec.Dice.hasPeriod (Meaning.bytes rolls.val) period.val ⦄ := by
  unfold repeats
  apply WP.spec_mono (repeats_loop_spec _ rolls period true (by simp) (by simp))
  intro b hb
  simpa [Spec.Dice.hasPeriod, Meaning.bytes] using hb

private theorem valid_loop_spec (iter : core.slice.iter.Iter U8) (valid : Bool) :
    check_loop iter valid ⦃ b =>
      b = (valid && (Meaning.bytes (iter.slice.val.drop iter.i)).all Spec.Dice.isThrow) ⦄ := by
  unfold check_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, hn ⟩ | ⟨ hge, rfl ⟩
  · simp only
    split
    · rename_i lower
      simp only [Std.bind_ok]
      apply WP.spec_mono (valid_loop_spec iter' _)
      intro b hb
      rw [hb, hs, hn, List.drop_eq_getElem_cons hlt]
      have lo : 49 ≤ iter.slice.val[iter.i].val := lower
      simp only [Meaning.bytes, List.map_cons, List.all_cons, Spec.Dice.isThrow,
        byte_val, lo, decide_true, Bool.true_and, Bool.and_assoc]
      rfl
    · rename_i lower
      simp only [Std.bind_ok]
      apply WP.spec_mono (valid_loop_spec iter' _)
      intro b hb
      rw [hb, hs, hn, List.drop_eq_getElem_cons hlt]
      have lo : ¬ 49 ≤ iter.slice.val[iter.i].val := lower
      simp only [Meaning.bytes, List.map_cons, List.all_cons, Spec.Dice.isThrow,
        byte_val, lo, decide_false, Bool.false_and, Bool.and_false]
  · simp [WP.spec_ok, List.drop_eq_nil_of_le hge, Meaning.bytes]
termination_by iter.slice.val.length - iter.i
decreasing_by all_goals rw [hs, hn]; omega

private theorem frequent_loop_spec (iter : core.ops.range.Range U8) (rolls : Slice U8)
    (length : DiceLength) (bad : Bool) (room : rolls.val.length ≤ 256) :
    bad_dice_loop0 iter rolls length bad ⦃ b => b = (bad ||
      (List.range' iter.start.val (iter.end.val - iter.start.val)).any
        (fun face => Spec.Dice.tooOften (size length) (Meaning.bytes rolls.val) (UInt8.ofNat face))) ⦄ := by
  unfold bad_dice_loop0
  by_cases hlt : iter.start.val < iter.end.val
  · step with core.iter.range.IteratorRange.next_UScalar_some_spec
      (cloneInst := core.clone.CloneU8) (partialOrdInst := core.cmp.PartialOrdU8)
      (by intro x; rfl) (by intro a b; rfl) iter hlt as ⟨ o, iter', found, hs, he ⟩
    subst o
    simp only
    step as ⟨ n, hn, small ⟩
    have face : Meaning.byte iter.start = UInt8.ofNat iter.start.val := by
      apply UInt8.toNat_inj.mp
      simp [byte_val, Nat.mod_eq_of_lt (show iter.start.val < 256 from iter.start.hBounds)]
    have finish (b : Bool)
        (hb : b = Spec.Dice.tooOften (size length) (Meaning.bytes rolls.val) (Meaning.byte iter.start)) :
        bad_dice_loop0 iter' rolls length (bad || b) ⦃ value => value = (bad ||
          (List.range' iter.start.val (iter.end.val - iter.start.val)).any
            (fun face => Spec.Dice.tooOften (size length) (Meaning.bytes rolls.val) (UInt8.ofNat face))) ⦄ := by
      refine WP.spec_mono (frequent_loop_spec iter' rolls length _ room) ?_
      intro value hv
      simp [hv, hs, he, hb, face, range_more _ _ hlt, Bool.or_assoc]
    cases length
    · simp only
      step as ⟨ n2, hn2 ⟩
      apply finish
      simp [Spec.Dice.tooOften, size, Meaning.bytes, hn2, hn, Nat.mul_comm]
    · simp only
      step as ⟨ n5, hn5 ⟩
      step as ⟨ l2, hl2 ⟩
      apply finish
      simp [Spec.Dice.tooOften, size, Meaning.bytes, hn5, hl2, hn, Nat.mul_comm]
  · step with core.iter.range.IteratorRange.next_UScalar_none_spec
      (cloneInst := core.clone.CloneU8) (partialOrdInst := core.cmp.PartialOrdU8)
      (by intro a b; rfl) iter (by omega) as ⟨ o, iter', found, same ⟩
    subst o
    simp [WP.spec_ok, show iter.end.val - iter.start.val = 0 by omega]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

private theorem periodic_loop_spec (iter : core.ops.range.Range Usize) (rolls : Slice U8) (bad : Bool) :
    bad_dice_loop1 iter rolls bad ⦃ b => b = (bad ||
      (List.range' iter.start.val (iter.end.val - iter.start.val)).any
        (Spec.Dice.hasPeriod (Meaning.bytes rolls.val))) ⦄ := by
  unfold bad_dice_loop1
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ b, hb ⟩
    apply WP.spec_mono (periodic_loop_spec iter' rolls _)
    intro value hv
    simpa [hv, hs, he, hb, range_more _ _ hlt, Bool.or_assoc]
  · simp [WP.spec_ok, show iter.end.val - iter.start.val = 0 by omega]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem bad_dice_spec (rolls : Slice U8) (length : DiceLength)
    (room : rolls.val.length ≤ 256) : bad_dice rolls length ⦃ b =>
      b = Spec.Dice.badDice (size length) (Meaning.bytes rolls.val) ⦄ := by
  unfold bad_dice
  step with frequent_loop_spec _ rolls length false room as ⟨ frequent, hf ⟩
  apply WP.spec_mono (periodic_loop_spec _ rolls frequent)
  intro b h
  simpa [h, hf, Spec.Dice.badDice]

@[step]
theorem check_spec (rolls : Slice U8) (length : DiceLength) :
    check rolls length ⦃ answer =>
      (match answer with | Ok () => none | Err reason => some (refusal reason)) =
        Spec.Dice.check (size length) (Meaning.bytes rolls.val) ⦄ := by
  unfold check
  step as ⟨ least, hleast ⟩
  split
  · rename_i short
    have short' : rolls.val.length < (size length).minimum := by simpa [hleast] using short
    simp [Spec.Dice.check, Meaning.bytes, short', WP.spec_ok, refusal]
  · rename_i short
    have short' : ¬ rolls.val.length < (size length).minimum := by simpa [hleast] using short
    split
    · rename_i long
      have long' : 256 < rolls.val.length := by simpa [MAX_THROWS] using long
      simp [Spec.Dice.check, Meaning.bytes, short', Spec.Dice.limit, long', WP.spec_ok, refusal]
    · rename_i long
      have room : rolls.val.length ≤ 256 := by
        have h : ¬ 256 < rolls.val.length := by simpa [MAX_THROWS] using long
        omega
      step as ⟨ iter, hs, hi ⟩
      step with valid_loop_spec iter true as ⟨ valid, hv ⟩
      simp only [hs, hi, List.drop_zero, Bool.true_and] at hv
      split
      · rename_i good
        have valid_rolls : (Meaning.bytes rolls.val).all Spec.Dice.isThrow = true := hv.symm.trans good
        step as ⟨ bad, hb ⟩
        cases bad <;> simp [Spec.Dice.check, Spec.Dice.limit, WP.spec_ok, refusal,
          Proofs.bytes_length, short', show ¬ 256 < rolls.val.length by omega, valid_rolls, ← hb]
      · rename_i invalid
        simp [Spec.Dice.check, Spec.Dice.limit, ← hv, invalid, WP.spec_ok, refusal,
          Proofs.bytes_length, short', show ¬ 256 < rolls.val.length by omega]


/-! ## Entropy and checksum as words -/

open Spec.Bip39 Proofs.Seed

private theorem bit_at (count n i : Nat) (h : i < count) :
    (bits count n)[i]'(by simpa using h) = n.testBit (count - 1 - i) := by
  induction count generalizing n with
  | zero => omega
  | succ count ih =>
    change (bits count (n / 2) ++ [decide (n % 2 = 1)])[i]'(by simp; omega) = _
    by_cases earlier : i < count
    · rw [List.getElem_append_left (by simpa using earlier), ih _ earlier]
      rw [← Nat.shiftRight_one, Nat.testBit_shiftRight]
      congr 1
      omega
    · have last : i = count := by omega
      subst i
      rw [List.getElem_append_right (by simp)]
      simp [Nat.testBit_eq_decide_div_mod_eq]

private theorem byte_bit (bytes : List UInt8) (i : Nat) (h : i < 8 * bytes.length) :
    (bitsOfBytes bytes)[i]'(by simpa [bitsOfBytes_length] using h) =
      (bytes[i / 8]'(by omega)).toNat.testBit (7 - i % 8) := by
  induction bytes generalizing i with
  | nil => simp at h
  | cons byte bytes ih =>
    simp only [bitsOfBytes, List.flatMap_cons]
    by_cases first : i < 8
    · rw [List.getElem_append_left (by simpa using first), bit_at _ _ _ first]
      simp [Nat.div_eq_of_lt first, Nat.mod_eq_of_lt first]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [bits_length]
      have tail : i - 8 < 8 * bytes.length := by simp at h; omega
      change (bitsOfBytes bytes)[i - 8]'(by simpa [bitsOfBytes_length] using tail) = _
      rw [ih _ tail]
      have idx : i / 8 = (i - 8) / 8 + 1 := by omega
      have bit : i % 8 = (i - 8) % 8 := by omega
      simp [idx, bit]

private theorem bits_byte_append (entropy : Slice U8) (checksum : U8) (i : Nat)
    (bound : i < 8 * (entropy.val.length + 1)) :
    (bitsOfBytes (Meaning.bytes (entropy.val ++ [checksum])))[i]'(by
      simpa [bitsOfBytes_length, Meaning.bytes] using bound) =
      (if h : i / 8 < entropy.val.length then entropy.val[i / 8] else checksum).val.testBit
        (7 - i % 8) := by
  rw [byte_bit _ _ (by simpa [Meaning.bytes] using bound)]
  by_cases h : i / 8 < entropy.val.length
  · simp [Meaning.bytes, List.getElem_append_left, h, byte_val]
  · have last : i / 8 = entropy.val.length := by omega
    simp [Meaning.bytes, List.getElem_append_right, last, byte_val]

private theorem word_number_loop_spec (iter : core.ops.range.Range Usize) (entropy : Slice U8)
    (checksum : U8) (number : Usize) (start : Nat)
    (h_start : start ≤ iter.start.val) (h_progress : iter.start.val ≤ iter.end.val)
    (h_end : iter.end.val ≤ start + 11 ∧ iter.end.val ≤ 8 * (entropy.val.length + 1))
    (h_number : number.val = ofBits (((bitsOfBytes (Meaning.bytes (entropy.val ++ [checksum]))).drop
        start).take (iter.start.val - start))) :
    word_number_loop iter entropy checksum number ⦃ n =>
      n.val = ofBits (((bitsOfBytes (Meaning.bytes (entropy.val ++ [checksum]))).drop start).take
        (iter.end.val - start)) ∧ n.val < 2048 ⦄ := by
  let bits := bitsOfBytes (Meaning.bytes (entropy.val ++ [checksum]))
  have bits_len : bits.length = 8 * (entropy.val.length + 1) := by
    simp [bits, bitsOfBytes_length, Meaning.bytes]
  have below : number.val < 2048 := by
    obtain ⟨ _, small ⟩ := bits_ofBits ((bits.drop start).take (iter.start.val - start))
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at small
    have power : 2 ^ (iter.start.val - start) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
    change number.val = ofBits ((bits.drop start).take (iter.start.val - start)) at h_number
    omega
  unfold word_number_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ byte_index, index_value ⟩
    have byte_read : (if byte_index < Slice.len entropy
        then Slice.index_usize entropy byte_index else ok checksum) ⦃ byte =>
          byte = if h : iter.start.val / 8 < entropy.val.length
            then entropy.val[iter.start.val / 8] else checksum ⦄ := by
      split
      · rename_i h
        step as ⟨ b, hb ⟩
        have ok : iter.start.val / 8 < entropy.val.length := by simpa [← index_value] using h
        simp [hb, index_value, ok]
      · rename_i h
        have last : ¬ iter.start.val / 8 < entropy.val.length := by simpa [← index_value] using h
        simp [WP.spec_ok, last]
    step with byte_read as ⟨ byte, hbyte ⟩
    step as ⟨ doubled, hdouble ⟩
    step as ⟨ offset, hoffset ⟩
    step as ⟨ shift, hshift ⟩
    step as ⟨ shifted, hshifted ⟩
    simp only [lift, Std.bind_ok]
    step as ⟨ next, hnext ⟩
    have pos : iter.start.val < bits.length := by omega
    have bit : bits[iter.start.val]'pos = byte.val.testBit (7 - iter.start.val % 8) := by
      simpa [bits, hbyte] using bits_byte_append entropy checksum iter.start.val (by omega)
    have digit : (shifted.val % 2) = (bits[iter.start.val]'pos).toNat := by
      rw [bit, Nat.testBit_eq_decide_div_mod_eq, hshifted, Nat.shiftRight_eq_div_pow, hshift, hoffset]
      rcases Nat.mod_two_eq_zero_or_one (byte.val / 2 ^ (7 - iter.start.val % 8)) with h | h
      · simp [h]
      · simp [h]
    have he' := congrArg (fun n : Usize => n.val) he
    refine WP.spec_mono (word_number_loop_spec iter' entropy checksum next start
      (by omega) (by omega) (by omega) ?_) (fun n h => by simpa [he] using h)
    have add_bit : ((bits.drop start).take (iter'.start.val - start)) =
        ((bits.drop start).take (iter.start.val - start)) ++ [bits[iter.start.val]'pos] := by
      rw [hs, show iter.start.val + 1 - start = iter.start.val - start + 1 by omega,
        List.take_succ_eq_append_getElem (by simp; omega)]
      simp [show start + (iter.start.val - start) = iter.start.val by omega]
    change next.val = ofBits ((bits.drop start).take (iter'.start.val - start))
    rw [add_bit, ofBits_snoc, ← h_number, hnext, hdouble]
    have fit : bits[iter.start.val].toNat < 2 ^ System.Platform.numBits := by
      have := bits[iter.start.val].toNat_lt
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    simp [digit, UScalar.cast_val_eq, Nat.mod_eq_of_lt fit]
  · have ended : iter.start.val = iter.end.val := by omega
    simp only [WP.spec_ok]
    exact ⟨ by simpa [ended] using h_number, below ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem word_number_spec (entropy : Slice U8) (checksum : U8) (start : Usize)
    (bound : start.val + 11 ≤ 8 * (entropy.val.length + 1))
    (small : start.val ≤ 256) :
    word_number entropy checksum start ⦃ n =>
      n.val = ofBits (((bitsOfBytes (Meaning.bytes (entropy.val ++ [checksum]))).drop start.val).take 11)
        ∧ n.val < 2048 ⦄ := by
  unfold word_number
  step as ⟨ finish, hfinish ⟩
  apply WP.spec_mono (word_number_loop_spec _ entropy checksum 0#usize start.val
    (by simp) (by simp; omega) (by simp; omega) (by simp [ofBits]))
  intro n h
  simpa [hfinish] using h

private theorem packed_word_loop_spec (iter : core.ops.range.Range Usize) (number : Usize) (word : U64)
    (h_end : iter.end.val = 2048) (small : number.val < 2048)
    (done : word.val = if number.val < iter.start.val then pack wordList[number.val]! else 0) :
    packed_word_loop iter number word ⦃ w => w.val = pack wordList[number.val]! ⦄ := by
  unfold packed_word_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only [lift, Std.bind_ok]
    step as ⟨ row_index, hr ⟩
    step as ⟨ col_index, hc ⟩
    step as ⟨ row, hrow ⟩
    step as ⟨ entry, hentry ⟩
    simp only [masked_word, lift, Std.bind_ok]
    have locate : entry.val = pack wordList[iter.start.val]! := by
      obtain ⟨ correct, eq, value ⟩ :=
        table_get iter.start.val (by omega) row (by rw [← hr, hrow]; exact List.getElem?_eq_getElem _)
      have same : entry = correct := by
        rw [← hc, List.getElem?_eq_getElem (by simp; omega), ← hentry] at eq
        exact Option.some.inj eq
      rw [same, value, getElem!_pos]
    refine packed_word_loop_spec iter' number _ (by rw [he, h_end]) small ?_
    by_cases selected : iter.start = number
    · have equal : iter.start.val = number.val := congrArg UScalar.val selected
      have now : number.val < iter'.start.val := by omega
      have before : ¬ number.val < iter.start.val := by omega
      have all_ones : (core.num.U64.wrapping_sub 0#u64 (UScalar.cast_fromBool .U64 true)).bv =
          BitVec.allOnes 64 := by decide
      have empty : word = 0#u64 := UScalar.eq_of_val_eq (by simpa [before] using done)
      rw [if_pos now, ← equal, ← locate]
      have e : (word ||| (entry &&& core.num.U64.wrapping_sub 0#u64
          (UScalar.cast_fromBool .U64 (decide (iter.start = number)))) : U64) = entry := by
        apply U64.bv_eq_imp_eq
        simp [empty, selected, all_ones]
      rw [e]
    · have other : iter.start.val ≠ number.val := fun e => selected (UScalar.eq_of_val_eq e)
      have unchanged : number.val < iter'.start.val ↔ number.val < iter.start.val := by omega
      have none : core.num.U64.wrapping_sub 0#u64 (UScalar.cast_fromBool .U64 false) = 0#u64 := by decide
      simpa [selected, none, unchanged] using done
  · simp [WP.spec_ok, done, show number.val < iter.start.val by omega]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem packed_word_spec (number : Usize) (small : number.val < 2048) :
    packed_word number ⦃ w => w.val = pack wordList[number.val]! ⦄ := by
  unfold packed_word
  exact packed_word_loop_spec _ number _ (by simp) small (by simp)


private theorem pack_eq_bigEndian (letters : List UInt8) :
    pack letters = Spec.ofBigEndian letters := by
  induction letters using List.reverseRecOn with
  | nil => rfl
  | append_singleton letters b ih =>
    rw [pack_snoc, ih]; simp [Spec.ofBigEndian, Spec.ofLittleEndian, Nat.add_comm, Nat.mul_comm]

private theorem unpack (letters : List UInt8) (word : U64) (shape : 0 ∉ letters ∧ letters.length ≤ 8)
    (packed : word.val = pack letters) : Meaning.diceWord word = letters := by
  have padded : (List.replicate (8 - letters.length) (0 : UInt8) ++ letters).length = 8 := by
    simp; omega
  have zeros (n : Nat) (rest : List UInt8) : pack (List.replicate n 0 ++ rest) = pack rest := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [pack, List.replicate_succ] using ih
  have same : Spec.ofBigEndian (List.replicate (8 - letters.length) 0 ++ letters) = word.val := by
    rw [← pack_eq_bigEndian, zeros, packed]
  rw [Meaning.diceWord, ← same, Proofs.Derive.bigEndian_of _ _ padded]
  simp only [List.filter_append, List.filter_replicate, bne_self_eq_false, List.nil_append]
  apply List.filter_eq_self.mpr
  intro b h
  exact bne_iff_ne.mpr fun e => shape.1 (e ▸ h)

private theorem first_bits (bytes : List UInt8) (head : UInt8) (tail : List UInt8) (n : Nat)
    (h : n ≤ 8) :
    (bitsOfBytes (bytes ++ [head])).take (8 * bytes.length + n) =
        bitsOfBytes bytes ++ (bitsOfBytes (head :: tail)).take n := by
  rw [show bitsOfBytes (bytes ++ [head]) = bitsOfBytes bytes ++ bits 8 head.toNat by
        simp [bitsOfBytes]]
  rw [← bitsOfBytes_length bytes, List.take_append, Nat.add_sub_cancel_left]
  simp [bitsOfBytes, List.take_append_of_le_length, h]

private theorem output_length (entropy : List UInt8) (h : entropy.length = 16 ∨ entropy.length = 32) :
    (bitsOfBytes entropy ++ checksum entropy).length = 8 * entropy.length + entropy.length / 4 := by
  rcases h with h | h <;> simp [checksum, bitsOfBytes_length, h]

private theorem word_at (entropy : List UInt8) (checksumBytes : List UInt8) (c : UInt8)
    (h : entropy.length = 16 ∨ entropy.length = 32) (hc : checksumBytes = Spec.sha256 entropy)
    (head : checksumBytes[0]! = c) (i : Nat)
    (hi : 11 * (i + 1) ≤ 8 * entropy.length + entropy.length / 4) :
    ofBits (((bitsOfBytes (entropy ++ [c])).drop (11 * i)).take 11) = (numbers entropy)[i]! := by
  have more : checksumBytes ≠ [] := by rw [hc]; intro eq; simpa [eq] using Proofs.sha256_length entropy
  obtain ⟨ tail, split ⟩ : ∃ tail, checksumBytes = c :: tail := by
    cases checksumBytes with
    | nil => exact (more rfl).elim
    | cons b rest => exact ⟨ rest, by simpa using head ⟩
  have all : (bitsOfBytes (entropy ++ [c])).take (8 * entropy.length + entropy.length / 4) =
      bitsOfBytes entropy ++ checksum entropy := by
    rw [first_bits _ _ tail _ (by rcases h with h | h <;> omega), ← split, hc, checksum]
    congr 2
    omega
  have index : i < (bitsOfBytes entropy ++ checksum entropy).length / 11 := by
    rw [output_length _ h]
    omega
  rw [numbers, Spec.pieces, List.map_map, getElem!_pos _ _ (by simpa using index)]
  simp [← all, List.drop_take, List.take_take, Nat.min_eq_left (show 11 ≤ 8 * entropy.length +
    entropy.length / 4 - 11 * i from by omega)]

theorem list_words (entropy : List UInt8) (h : entropy.length = 16 ∨ entropy.length = 32) :
    (numbers entropy).length = (8 * entropy.length + entropy.length / 4) / 11 := by
  simp [numbers, Spec.pieces, output_length _ h]

theorem words_loop_spec (iter : core.ops.range.Range Usize) (entropy : Slice U8)
    (words : Array U64 24#usize) (digest : Array U8 32#usize)
    (hlen : entropy.val.length = 16 ∨ entropy.val.length = 32)
    (hd : Meaning.bytes digest.val = Spec.sha256 (Meaning.bytes entropy.val))
    (h_end : 11 * iter.end.val = 8 * entropy.val.length + entropy.val.length / 4)
    (room : iter.end.val ≤ 24) (progress : iter.start.val ≤ iter.end.val)
    (done : ∀ i (h : i < words.val.length), words.val[i].val =
      if i < iter.start.val then pack wordList[(numbers (Meaning.bytes entropy.val))[i]!]! else 0) :
    words_of_loop iter entropy words digest ⦃ result =>
      ∀ i (h : i < result.val.length), result.val[i].val =
        if i < iter.end.val then pack wordList[(numbers (Meaning.bytes entropy.val))[i]!]! else 0 ⦄ := by
  unfold words_of_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ c, hc ⟩
    step as ⟨ start, hstart ⟩
    have fits : start.val + 11 ≤ 8 * (entropy.val.length + 1) := by
      rcases hlen with h | h <;> omega
    step with word_number_spec entropy c start fits (by omega) as ⟨ number, hn, small ⟩
    step as ⟨ word, hw ⟩
    step as ⟨ out, hout ⟩
    have exact_number : number.val = (numbers (Meaning.bytes entropy.val))[iter.start.val]! := by
      rw [hn, hstart]
      simp only [Meaning.bytes, List.map_append, List.map_singleton]
      exact word_at _ _ _ (by simpa [Meaning.bytes] using hlen) hd
        (by simp [Meaning.bytes, getElem!_pos, hc])
        iter.start.val (by simpa [Meaning.bytes] using (show 11 * (iter.start.val + 1) ≤
          8 * entropy.val.length + entropy.val.length / 4 from by omega))
    have he' := congrArg (fun n : Usize => n.val) he
    refine WP.spec_mono (words_loop_spec iter' entropy out digest hlen hd (by omega) (by omega)
      (by omega) ?_) ?_
    · intro i hi
      have in_words : i < words.val.length := by simpa using hi
      simp only [hout, Array.set_val_eq, List.getElem_set]
      split
      · rename_i here
        subst i
        rw [if_pos (by omega), hw, exact_number]
      · rename_i other
        rw [done i in_words]
        congr 1
        exact propext (by omega)
    · intro result h
      simpa [he] using h
  · have at_end : iter.start.val = iter.end.val := by omega
    simpa [WP.spec_ok, at_end] using done
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega


/-- The array holds the words of this entropy, one for each entry, and then zeros. -/
def Spells (words : Array U64 24#usize) (entropy : List UInt8) : Prop :=
  ∀ i (h : i < words.val.length), words.val[i].val =
    if i < (numbers entropy).length then pack wordList[(numbers entropy)[i]!]! else 0

theorem number_small {entropy : List UInt8} {n : Nat} (h : n ∈ numbers entropy) : n < 2048 := by
  obtain ⟨ group, present, rfl ⟩ := List.mem_map.mp h
  have short : group.length ≤ 11 := by
    obtain ⟨ j, _, rfl ⟩ := List.mem_map.mp present
    simp [Nat.min_le_left]
  exact (bits_ofBits group).2.trans_le (Nat.pow_le_pow_right (by decide) short)

theorem unpack_words {words : Array U64 24#usize} {entropy : List UInt8}
    (room : (numbers entropy).length ≤ 24) (packed : Spells words entropy) :
    Meaning.diceSentence (numbers entropy).length words.val = sentence entropy := by
  unfold Meaning.diceSentence sentence
  congr 1
  apply List.ext_get
  · simp [Nat.min_eq_left room]
  · intro i hi _
    have before : i < (numbers entropy).length := by simpa [Nat.min_eq_left room] using hi
    have ⟨ nozero, _, fits, _ ⟩ := word_shape _ (word_mem (number_small (List.getElem_mem before)))
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_take]
    apply unpack _ _ ⟨ nozero, fits ⟩
    rw [packed i (by simp; omega), if_pos before, getElem!_pos (numbers entropy) i before]

/-- Entropy of 16 or 32 bytes gives its words. -/
@[step]
theorem words_of_spec (entropy : Slice U8) (words : Array U64 24#usize)
    (sizes : entropy.val.length = 16 ∨ entropy.val.length = 32)
    (empty : words = Array.repeat 24#usize 0#u64) :
    words_of entropy words ⦃ count out =>
      count.val = (numbers (Meaning.bytes entropy.val)).length ∧ count.val ≤ 24 ∧
        Spells out (Meaning.bytes entropy.val) ⦄ := by
  unfold words_of
  step as ⟨ quarter, h_quarter ⟩
  step as ⟨ count, h_count ⟩
  step as ⟨ digest, h_digest ⟩
  have len : (numbers (Meaning.bytes entropy.val)).length = count.val := by
    rw [list_words _ (by simpa [Meaning.bytes] using sizes)]
    simp only [Meaning.bytes, List.length_map]
    rcases sizes with h | h <;> simp [h, h_count, h_quarter]
  have room : count.val ≤ 24 := by rcases sizes with h | h <;> simp [h, h_count, h_quarter]
  step with words_loop_spec { start := 0#usize, «end» := count } entropy words
    digest sizes h_digest (by rcases sizes with h | h <;> simp [h, h_count, h_quarter]) room (by simp)
    (by subst empty; intro i hi; simp only [Array.repeat_val, List.getElem_replicate,
      UScalar.ofNatCore_val_eq, Nat.not_lt_zero, ite_false]) as ⟨ output, h ⟩
  exact ⟨ len.symm, room, by rw [Spells, len]; exact h ⟩

private theorem take_entropy (length : DiceLength) (d : Array U8 32#usize) :
    (match length with
      | .Twelve => core.slice.index.SliceIndexRangeToUsizeSlice.index
          { «end» := 16#usize } d.to_slice
      | .TwentyFour => core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice U8)) d ()) ⦃ entropy =>
      Meaning.bytes entropy.val = (Meaning.bytes d.val).take (size length).entropyBytes ∧
      entropy.val.length = (size length).entropyBytes ⦄ := by
  cases length
  · simp only
    step as ⟨ s, hs ⟩
    simp [hs, Meaning.bytes, size, Spec.Dice.Length.entropyBytes]
  · change ok d.to_slice ⦃ entropy =>
      Meaning.bytes entropy.val = (Meaning.bytes d.val).take 32 ∧ entropy.val.length = 32 ⦄
    simp [WP.spec_ok, Meaning.bytes]

def wordCount : DiceLength → Nat
  | .Twelve => 12
  | .TwentyFour => 24

def answer (length : DiceLength) (result : core.result.Result Unit DiceRefusal × Array U64 24#usize) :
    Except Spec.Dice.Refusal (List UInt8) :=
  match result.1 with
  | Ok () => .ok (Meaning.diceSentence (wordCount length) result.2.val)
  | Err reason => .error (refusal reason)

@[step]
theorem words_spec (rolls : Slice U8) (length : DiceLength) (words : Array U64 24#usize) :
    words_from_dice rolls length words ⦃ result =>
      answer length result = Spec.Dice.fromThrows (size length) (Meaning.bytes rolls.val) ∧
      (result.1 = Ok () →
        Spells result.2 (Spec.Dice.entropy (size length) (Meaning.bytes rolls.val)) ∧
        (numbers (Spec.Dice.entropy (size length) (Meaning.bytes rolls.val))).length =
          wordCount length) ⦄ := by
  unfold words_from_dice
  step as ⟨ checked, exact_check ⟩
  cases checked with
  | Err reason => simpa [answer, Spec.Dice.fromThrows, ← exact_check, WP.spec_ok,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]
  | Ok u =>
    cases u
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step as ⟨ d, hd ⟩
    refine WP.spec_bind (Pₘ := fun entropy =>
      Meaning.bytes entropy.val = (Meaning.bytes d.val).take (size length).entropyBytes ∧
      entropy.val.length = (size length).entropyBytes) ?_ ?_
    · cases length <;> exact take_entropy _ _
    intro entropy ⟨ hentropy, hlen ⟩
    have sizes : entropy.val.length = 16 ∨ entropy.val.length = 32 := by
      cases length <;> simp [hlen, size, Spec.Dice.Length.entropyBytes]
    step with words_of_spec entropy _ sizes rfl as ⟨ count, output, h_count, room, h ⟩
    have len : (numbers (Meaning.bytes entropy.val)).length = wordCount length := by
      rw [list_words _ (by simpa [Meaning.bytes] using sizes)]
      cases length <;> simp [Meaning.bytes, hlen, wordCount, size, Spec.Dice.Length.entropyBytes]
    have said := unpack_words (by omega) h
    rw [len] at said
    rw [hentropy, hd] at said h len
    exact ⟨ by simpa [answer, Spec.Dice.fromThrows, ← exact_check, Spec.Dice.entropy] using said,
      fun _ => ⟨ h, len ⟩ ⟩

end Proofs.Dice
