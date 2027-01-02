import OxivaultSigner.Generated.Words
import OxivaultSigner.Proofs.WordList
import OxivaultSigner.Proofs.Hmac

/-!
# Seed words

The Rust code reads the sentence once. After each word it holds the numbers of the words so far as
bits. The proof has three parts: words as numbers, numbers as bits, and that a sentence can be cut into
words in one way only.
-/

open Aeneas Aeneas.Std Result core_rs core_rs.words Spec Spec.Bip39

namespace Proofs.Seed

/-! ## Words as numbers -/

theorem pack_snoc (w : List UInt8) (b : UInt8) : pack (w ++ [b]) = pack w * 256 + b.toNat := by
  simp [pack]

theorem pack_bound (w : List UInt8) : pack w < 256 ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [pack]
  | append_singleton w b ih =>
    rw [pack_snoc, List.length_append, List.length_singleton, pow_succ]
    have := b.toNat_lt
    omega

theorem pack_large (w : List UInt8) (h : 0 ∉ w) (long : w ≠ []) :
    256 ^ (w.length - 1) ≤ pack w := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl long
  | append_singleton w b ih =>
    rw [pack_snoc, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    have hb : b.toNat ≠ 0 := fun e => h (by
      rw [show b = 0 from UInt8.toNat_inj.mp e]; simp)
    rcases eq_or_ne w [] with rfl | some_w
    · simp [pack]; omega
    · have := ih (fun m => h (by simp [m])) some_w
      obtain ⟨ n, hn ⟩ : ∃ n, w.length = n + 1 :=
        ⟨ w.length - 1, by have := List.length_pos_iff.mpr some_w; omega ⟩
      rw [hn, Nat.add_sub_cancel] at this
      rw [hn, pow_succ]
      omega

theorem pack_inj (v w : List UInt8) (hv : 0 ∉ v) (hw : 0 ∉ w) (e : pack v = pack w) : v = w := by
  induction v using List.reverseRecOn generalizing w with
  | nil =>
    by_contra some_w
    have large := pack_large w hw (Ne.symm some_w)
    rw [← e] at large
    have : 0 < 256 ^ (w.length - 1) := by positivity
    exact absurd large (by simp [pack])
  | append_singleton v b ih =>
    induction w using List.reverseRecOn with
    | nil =>
      have large := pack_large _ hv (by simp)
      rw [e] at large
      exact absurd large (by simp [pack])
    | append_singleton w c _ =>
      rw [pack_snoc, pack_snoc] at e
      have h1 := b.toNat_lt
      have h2 := c.toNat_lt
      rw [ih w (fun m => hv (by simp [m])) (fun m => hw (by simp [m])) (by omega),
        show b = c from UInt8.toNat_inj.mp (by omega)]

/-- `n` is the Rust number for the letters `w`: the largest number if no word can be like that. -/
def Letters (n : U64) (w : List UInt8) : Prop :=
  0 ∉ w ∧ w.length ≤ 8 ∧ n.val = pack w ∨ (0 ∈ w ∨ 8 < w.length) ∧ n.val = 2 ^ 64 - 1

/-- Only the number of a word is the number of its letters. -/
theorem letters_word {n : U64} {w word : List UInt8} (h : Letters n w) (m : word ∈ wordList) :
    n.val = pack word ↔ w = word := by
  obtain ⟨ h0, -, h8, small ⟩ := word_shape word m
  rcases h with ⟨ w0, w8, e ⟩ | ⟨ bad, e ⟩
  · exact ⟨ fun h => pack_inj _ _ w0 h0 (by rw [← e, h]), fun h => by rw [e, h] ⟩
  · constructor
    · intro h; omega
    · rintro rfl
      rcases bad with bad | bad
      · exact absurd bad h0
      · omega

@[step]
theorem letter_spec (r : Reading) (b : U8) (w : List UInt8) (h : Letters r.word w) :
    Reading.letter r b ⦃ r' =>
      Letters r'.word (w ++ [Meaning.byte b]) ∧ r' = { r with word := r'.word } ⦄ := by
  unfold Reading.letter
  have max : (core.num.U64.MAX).val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX]; rfl
  have zero : Meaning.byte b = 0 ↔ b = 0#u8 := by
    constructor
    · intro e
      apply UScalar.eq_of_val_eq
      have := congrArg UInt8.toNat e
      simpa [Meaning.byte] using this
    · rintro rfl; rfl
  split
  · rename_i b0
    simp only [WP.spec_ok]
    exact ⟨ .inr ⟨ .inl (by simp [zero.mpr b0]), max ⟩, trivial ⟩
  · rename_i b0
    have b0 : Meaning.byte b ≠ 0 := fun e => b0 (zero.mp e)
    step as ⟨ top, h_top ⟩
    have top_is : top.val = r.word.val / 2 ^ 56 := by
      rw [h_top, Nat.shiftRight_eq_div_pow]
    split
    · rename_i large
      have large : r.word.val / 2 ^ 56 ≠ 0 := fun e => by
        have : top = 0#u64 := UScalar.eq_of_val_eq (by rw [top_is, e]; rfl)
        simp [this] at large
      simp only [WP.spec_ok]
      refine ⟨ .inr ⟨ ?_, max ⟩, trivial ⟩
      rcases h with ⟨ w0, w8, e ⟩ | ⟨ bad, e ⟩
      · right
        by_contra short
        have := pack_bound w
        have : 256 ^ w.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by omega) (by simp at short; omega)
        omega
      · rcases bad with bad | bad
        · exact .inl (by simp [bad])
        · exact .inr (by simp; omega)
    · rename_i small
      have small : r.word.val / 2 ^ 56 = 0 := by rw [← top_is]; simpa using small
      step as ⟨ shifted, h_shifted ⟩
      simp only [lift, Std.bind_ok, WP.spec_ok]
      refine ⟨ ?_, trivial ⟩
      rcases h with ⟨ w0, w8, e ⟩ | ⟨ bad, e ⟩
      · left
        refine ⟨ by simp [w0, b0.symm], ?_, ?_ ⟩
        · by_contra long
          have : w.length = 8 := by simp at long; omega
          have := pack_large w w0 (by rintro rfl; simp at this)
          simp_all
          omega
        · have hb := b.hBounds
          have : (UScalar.cast .U64 b).val = b.val := by simp
          have s : shifted.val = r.word.val * 2 ^ 8 := by
            rw [h_shifted, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
            simp only [U64.size, U64.numBits, UScalarTy.numBits]
            omega
          rw [UScalar.val_or, this, s, pack_snoc, ← e, ← Nat.shiftLeft_eq,
            ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hb), Nat.shiftLeft_eq]
          simp [Meaning.byte]
      · exfalso; omega

/-! ## Finding a word -/

/-- What `find` says about a number: the place of the word, or that it is no word. -/
def Found (word : U64) (upTo : Nat) : Option Usize → Prop
  | some i => i.val < 2048 ∧ word.val = pack wordList[i.val]!
  | none => ∀ i < upTo, word.val ≠ pack wordList[i]!

@[step]
theorem find_loop_spec (iter : core.ops.range.Range Usize) (word : U64) (found : Option Usize)
    (h_end : iter.end.val = 2048) (h_start : iter.start.val ≤ 2048)
    (before : Found word iter.start.val found) :
    find_loop iter word found ⦃ r => Found word 2048 r ⦄ := by
  unfold find_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ i, hi ⟩
    step as ⟨ j, hj ⟩
    step as ⟨ row, h_row ⟩
    step as ⟨ x, hx ⟩
    obtain ⟨ y, hy, ey ⟩ := table_get iter.start.val (by omega) row (by
      rw [h_row, ← hi]; exact List.getElem?_eq_getElem _)
    have : x = y := by
      rw [← hj, List.getElem?_eq_getElem (by simp; omega)] at hy
      rw [hx]; exact Option.some.inj hy
    subst this
    have here : wordList[iter.start.val]! = wordList[iter.start.val]'(by simp; omega) :=
      getElem!_pos _ _ _
    split
    · rename_i same
      refine find_loop_spec iter' word _ (by rw [he, h_end]) (by omega) ?_
      exact ⟨ by omega, by rw [here, ← ey, same] ⟩
    · rename_i other
      refine find_loop_spec iter' word _ (by rw [he, h_end]) (by omega) ?_
      rcases found with - | i
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp (hs ▸ hk) with h | rfl
        · exact before k h
        · rw [here, ← ey]; exact fun e => other (UScalar.eq_of_val_eq e.symm)
      · exact before
  · simp only [WP.spec_ok]
    rcases found with - | i
    · exact fun k hk => before k (by omega)
    · exact before
termination_by iter.end.val - iter.start.val
decreasing_by all_goals (rw [he, hs]; omega)

@[step]
theorem find_spec (word : U64) : find word ⦃ r => Found word 2048 r ⦄ := by
  unfold find
  exact find_loop_spec _ _ _ (by simp) (by simp) (fun i hi => by simp at hi)

/-! ## Numbers as bits -/

@[simp] theorem bits_length (count n : Nat) : (bits count n).length = count := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih => simp [bits, ih]

theorem bits_add (a b n : Nat) : bits (a + b) n = bits a (n / 2 ^ b) ++ bits b n := by
  induction b generalizing n with
  | zero => simp [bits]
  | succ b ih =>
    rw [← Nat.add_assoc, bits, ih, bits, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm,
      List.append_assoc]

theorem bits_mod (count n : Nat) : bits count (n % 2 ^ count) = bits count n := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih =>
    have half : n % 2 ^ (count + 1) / 2 = n / 2 % 2 ^ count := by
      rw [pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have last : n % 2 ^ (count + 1) % 2 = n % 2 :=
      Nat.mod_mod_of_dvd _ (Dvd.intro_left _ (pow_succ 2 count).symm)
    rw [bits, bits, half, last, ih]

theorem ofBits_snoc (l : List Bool) (b : Bool) : ofBits (l ++ [b]) = 2 * ofBits l + b.toNat := by
  simp [ofBits]

theorem ofBits_bits (count n : Nat) (h : n < 2 ^ count) : ofBits (bits count n) = n := by
  induction count generalizing n with
  | zero => simp [bits, ofBits]; omega
  | succ count ih =>
    rw [bits, ofBits_snoc, ih _ (by rw [pow_succ] at h; omega)]
    rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e] <;> omega

theorem bits_inj {count m n : Nat} (hm : m < 2 ^ count) (hn : n < 2 ^ count)
    (h : bits count m = bits count n) : m = n := by
  rw [← ofBits_bits count m hm, h, ofBits_bits count n hn]

theorem bits_ofBits (l : List Bool) : bits l.length (ofBits l) = l ∧ ofBits l < 2 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [bits, ofBits]
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton, bits, ofBits_snoc, pow_succ]
    have := b.toNat_lt
    have half : (2 * ofBits l + b.toNat) / 2 = ofBits l := by omega
    rw [half, ih.1]
    refine ⟨ ?_, by omega ⟩
    cases b <;> simp

/-- Bits in groups of eleven are numbers below 2048. -/
theorem groups (k : Nat) (l : List Bool) (h : l.length = 11 * k) :
    ∃ ns : List Nat, (∀ n ∈ ns, n < 2048) ∧ ns.length = k ∧ l = ns.flatMap (bits 11) := by
  induction k generalizing l with
  | zero => exact ⟨ [], by simp, rfl, by simpa using h ⟩
  | succ k ih =>
    obtain ⟨ ns, small, len, e ⟩ := ih (l.drop 11) (by simp; omega)
    have eleven : (l.take 11).length = 11 := by simp; omega
    obtain ⟨ h1, h2 ⟩ := bits_ofBits (l.take 11)
    rw [eleven] at h1 h2
    refine ⟨ ofBits (l.take 11) :: ns, ?_, by simp [len], ?_ ⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | hn
      · exact h2
      · exact small n hn
    · rw [List.flatMap_cons, h1, ← e, List.take_append_drop]

theorem pieces_groups (ns : List Nat) (small : ∀ n ∈ ns, n < 2048) :
    (pieces 11 (ns.flatMap (bits 11))).map ofBits = ns := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns n ih =>
    rw [List.flatMap_append, List.flatMap_singleton, pieces_append 11 (by omega) _ _
      (by rw [List.length_flatMap]; simp) (by simp), List.map_append,
      ih fun m hm => small m (by simp [hm]), List.map_singleton,
      ofBits_bits _ _ (small n (by simp))]

theorem bitsOfBytes_length (bytes : List UInt8) :
    (bitsOfBytes bytes).length = 8 * bytes.length := by
  rw [bitsOfBytes, List.length_flatMap]; simp [Nat.mul_comm]

theorem bitsOfBytes_inj (a b : List UInt8) (h : bitsOfBytes a = bitsOfBytes b) : a = b := by
  have len := congrArg List.length h
  rw [bitsOfBytes_length, bitsOfBytes_length] at len
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp (by simpa using len.symm)).symm
  | cons x a ih =>
    rcases b with - | ⟨ y, b ⟩
    · simp at len
    · obtain ⟨ h1, h2 ⟩ := List.append_inj (by simpa [bitsOfBytes] using h) (by simp)
      rw [ih b h2 (by simpa using len),
        UInt8.toNat_inj.mp (bits_inj (count := 8) x.toNat_lt y.toNat_lt h1)]

/-! ## Cutting a sentence into words -/

/-- The words with these numbers, and a space behind each. -/
def text (ns : List Nat) : List UInt8 := ns.flatMap fun n => wordList[n]! ++ [0x20]

theorem word_mem {n : Nat} (h : n < 2048) : wordList[n]! ∈ wordList := by
  rw [getElem!_pos _ _ (by simpa using h)]; exact List.getElem_mem _

theorem word_inj {m n : Nat} (hm : m < 2048) (hn : n < 2048) (h : wordList[m]! = wordList[n]!) :
    m = n := by
  rw [getElem!_pos _ _ (by simpa using hm), getElem!_pos _ _ (by simpa using hn)] at h
  exact (wordList_nodup.getElem_inj_iff).mp h

/-- The part before the first space is one part only. -/
theorem before_space {v w a b : List UInt8} (hv : 0x20 ∉ v) (hw : 0x20 ∉ w)
    (h : v ++ 0x20 :: a = w ++ 0x20 :: b) : v = w ∧ a = b := by
  induction v generalizing w with
  | nil =>
    rcases w with - | ⟨ c, w ⟩
    · simpa using h
    · simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hw
  | cons c v ih =>
    rcases w with - | ⟨ d, w ⟩
    · simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hv
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨ rfl, e ⟩ := ih (fun m => hv (by simp [m])) (fun m => hw (by simp [m])) h.2
      exact ⟨ by rw [h.1], e ⟩

/-- What a text starts with is its first word. -/
theorem first_word {w t : List UInt8} {ns : List Nat} (hw : 0x20 ∉ w) (small : ∀ n ∈ ns, n < 2048)
    (h : w ++ 0x20 :: t = text ns) :
    ∃ n rest, ns = n :: rest ∧ w = wordList[n]! ∧ t = text rest := by
  rcases ns with - | ⟨ n, rest ⟩
  · simp [text] at h
  · refine ⟨ n, rest, rfl, ?_ ⟩
    rw [text, List.flatMap_cons, List.append_assoc] at h
    exact before_space hw (word_shape _ (word_mem (small n (by simp)))).2.1 h

theorem text_rest {ns ms : List Nat} {t : List UInt8} (hn : ∀ n ∈ ns, n < 2048)
    (hm : ∀ n ∈ ms, n < 2048) (h : text ns ++ t = text ms) :
    ∃ rest, ms = ns ++ rest ∧ t = text rest := by
  induction ns generalizing ms with
  | nil => exact ⟨ ms, rfl, h ⟩
  | cons n ns ih =>
    have shape := (word_shape _ (word_mem (hn n (by simp)))).2.1
    obtain ⟨ m, rest, rfl, e, e' ⟩ := first_word (t := text ns ++ t) shape hm
      (by rw [← h]; simp [text])
    obtain rfl := word_inj (hn n (by simp)) (hm m (by simp)) e
    obtain ⟨ rest', rfl, h' ⟩ := ih (fun k hk => hn k (by simp [hk]))
      (fun k hk => hm k (by simp [hk])) e'
    exact ⟨ rest', rfl, h' ⟩

theorem text_inj {ns ms : List Nat} (hn : ∀ n ∈ ns, n < 2048) (hm : ∀ n ∈ ms, n < 2048)
    (h : text ns = text ms) : ns = ms := by
  obtain ⟨ rest, rfl, e ⟩ := text_rest (t := []) hn hm (by simpa using h)
  have : rest = [] := by
    rcases rest with - | ⟨ n, rest ⟩
    · rfl
    · simp [text] at e
  simp [this]

/-- One space between two words, and one more behind the last. -/
theorem joined (ws : List (List UInt8)) (some_word : ws ≠ []) :
    List.intercalate [0x20] ws ++ [0x20] = ws.flatMap fun w => w ++ [0x20] := by
  induction ws with
  | nil => exact absurd rfl some_word
  | cons w ws ih =>
    rcases ws with - | ⟨ v, ws ⟩
    · simp [List.intercalate]
    · rw [List.flatMap_cons, ← ih (by simp)]
      simp [List.intercalate]

/-! ## The checksum -/

theorem checksum_is (entropy : List UInt8) (k : Nat) (h : entropy.length = 4 * k) (hk : k ≤ 8) :
    checksum entropy = bits k ((sha256 entropy)[0]!.toNat / 2 ^ (8 - k)) := by
  obtain ⟨ first, rest, e ⟩ : ∃ first rest, sha256 entropy = first :: rest := by
    rcases e : sha256 entropy with - | ⟨ first, rest ⟩
    · have := sha256_length entropy; simp [e] at this
    · exact ⟨ first, rest, rfl ⟩
  have cut := bits_add k (8 - k) first.toNat
  rw [show k + (8 - k) = 8 by omega] at cut
  rw [checksum, e, h, show 8 * (4 * k) / 32 = k by omega, bitsOfBytes, List.flatMap_cons, cut,
    List.append_assoc, List.take_left' (by simp)]
  rfl

/-- The lengths of entropy that BIP-39 allows. -/
abbrev Size (entropy : List UInt8) : Prop := entropy.length ∈ [16, 20, 24, 28, 32]

/-- The numbers of allowed entropy, and the sentence that they make. -/
theorem numbers_spec {entropy : List UInt8} (size : Size entropy) :
    ∃ k, 4 ≤ k ∧ k ≤ 8 ∧ entropy.length = 4 * k ∧ (numbers entropy).length = 3 * k ∧
      (∀ n ∈ numbers entropy, n < 2048) ∧
      (numbers entropy).flatMap (bits 11) = bitsOfBytes entropy ++ checksum entropy ∧
      sentence entropy ++ [0x20] = text (numbers entropy) := by
  obtain ⟨ k, h4, h8, hk ⟩ : ∃ k, 4 ≤ k ∧ k ≤ 8 ∧ entropy.length = 4 * k := by
    refine ⟨ entropy.length / 4, ?_ ⟩
    simp only [Size, List.mem_cons, List.not_mem_nil, or_false] at size
    omega
  obtain ⟨ ns, small, len, e ⟩ := groups (3 * k) (bitsOfBytes entropy ++ checksum entropy) (by
    rw [List.length_append, bitsOfBytes_length, checksum_is entropy k hk h8, bits_length]; omega)
  have same : numbers entropy = ns := by rw [numbers, e, pieces_groups ns small]
  refine ⟨ k, h4, h8, hk, by rw [same, len], by rwa [same], by rw [same, e], ?_ ⟩
  rw [sentence, same, joined _ (by
    intro none; have := congrArg List.length none; simp at this; simp [this] at len; omega)]
  simp [text, List.flatMap_map]

/-- When the words are known, the sentence is allowed exactly if their numbers are those of some entropy. -/
theorem sentence_iff {s : List UInt8} {ns : List Nat} (small : ∀ n ∈ ns, n < 2048)
    (cut : s ++ [0x20] = text ns) :
    IsSentence s ↔ ∃ entropy, Size entropy ∧ numbers entropy = ns := by
  constructor
  · rintro ⟨ entropy, size, rfl ⟩
    obtain ⟨ -, -, -, -, -, small', -, cut' ⟩ := numbers_spec size
    exact ⟨ entropy, size, text_inj small' small (cut'.symm.trans cut) ⟩
  · rintro ⟨ entropy, size, rfl ⟩
    obtain ⟨ -, -, -, -, -, -, -, cut' ⟩ := numbers_spec size
    exact ⟨ entropy, size, List.append_cancel_right (cut.trans cut'.symm) ⟩

/-- When the bits of the words are known, they are allowed exactly if the last bits are the checksum. -/
theorem numbers_iff {entropy : List UInt8} {ns : List Nat} {k x : Nat} (h4 : 4 ≤ k) (h8 : k ≤ 8)
    (small : ∀ n ∈ ns, n < 2048) (size : entropy.length = 4 * k) (x_small : x < 2 ^ k)
    (e : ns.flatMap (bits 11) = bitsOfBytes entropy ++ bits k x) :
    (x = (sha256 entropy)[0]!.toNat / 2 ^ (8 - k) → Size entropy ∧ numbers entropy = ns) ∧
      ((∃ entropy', Size entropy' ∧ numbers entropy' = ns) →
        x = (sha256 entropy)[0]!.toNat / 2 ^ (8 - k)) := by
  have first_small : (sha256 entropy)[0]!.toNat / 2 ^ (8 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show k + (8 - k) = 8 by omega]
    exact UInt8.toNat_lt _
  constructor
  · rintro rfl
    refine ⟨ by simp only [Size, List.mem_cons, List.not_mem_nil, or_false]; omega, ?_ ⟩
    rw [← checksum_is _ _ size h8] at e
    rw [numbers, ← e, pieces_groups ns small]
  · rintro ⟨ entropy', size', rfl ⟩
    obtain ⟨ k', h4', h8', size', -, -, e', - ⟩ := numbers_spec size'
    have lengths := congrArg List.length (e.symm.trans e')
    rw [checksum_is _ _ size' h8'] at lengths
    simp only [List.length_append, bitsOfBytes_length, bits_length] at lengths
    obtain rfl : k = k' := by omega
    obtain ⟨ h1, h2 ⟩ := List.append_inj (e.symm.trans e')
      (by rw [bitsOfBytes_length, bitsOfBytes_length]; omega)
    obtain rfl := bitsOfBytes_inj _ _ h1
    rw [checksum_is _ _ size h8] at h2
    exact bits_inj x_small first_small h2

/-! ## The Rust code -/

/-- The reading holds the words with these numbers. All their bits but the last 1 to 8 are in bytes. -/
structure Holds (r : Reading) (ns : List Nat) : Prop where
  small : ∀ n ∈ ns, n < 2048
  words : r.words.val = ns.length
  most : ns.length ≤ 24
  count : 8 * r.filled.val + r.bits.val = 11 * ns.length
  few : r.bits.val ≤ 8
  some_bit : ns ≠ [] → 0 < r.bits.val
  waiting : r.waiting.val < 2 ^ r.bits.val
  bits : ns.flatMap (bits 11) = bitsOfBytes (Meaning.bytes (r.entropy.val.take r.filled.val)) ++
    bits r.bits.val r.waiting.val

/-- Moving bits into bytes changes no bit. -/
@[step]
theorem add_loop_spec (entropy : Array U8 32#usize) (filled : Usize) (waiting count : U32)
    (all : List Bool) (most : 8 * filled.val + count.val ≤ 264) (n19 : count.val ≤ 19)
    (some_bit : 0 < count.val) (small : waiting.val < 2 ^ count.val)
    (e : all = bitsOfBytes (Meaning.bytes (entropy.val.take filled.val)) ++
      bits count.val waiting.val) :
    Reading.add_loop entropy filled waiting count ⦃ entropy' filled' waiting' count' =>
      8 * filled'.val + count'.val = 8 * filled.val + count.val ∧ 0 < count'.val ∧
        count'.val ≤ 8 ∧ waiting'.val < 2 ^ count'.val ∧
        all = bitsOfBytes (Meaning.bytes (entropy'.val.take filled'.val)) ++
          bits count'.val waiting'.val ⦄ := by
  unfold Reading.add_loop
  split
  · rename_i more
    have more : 8 < count.val := by simpa using more
    step as ⟨ left, h_left ⟩
    step as ⟨ high, h_high ⟩
    step as ⟨ byte, h_byte ⟩
    step as ⟨ entropy1, h_entropy ⟩
    step as ⟨ filled1, h_filled ⟩
    step as ⟨ one, h_one ⟩
    have h_one : one.val = 2 ^ left.val := by
      rw [h_one, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      · simp
      · have : 2 ^ left.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
        simp only [U32.size, U32.numBits, UScalarTy.numBits]
        simp; omega
    have positive : 0 < 2 ^ left.val := by positivity
    step as ⟨ rest, h_rest ⟩
    have split_at : count.val = 8 + left.val := by omega
    have high_is : high.val = waiting.val / 2 ^ left.val := by
      rw [h_high, Nat.shiftRight_eq_div_pow]
    have high_small : high.val < 2 ^ 8 := by
      rw [high_is, Nat.div_lt_iff_lt_mul positive, ← pow_add, ← split_at]; exact small
    have byte_is : (Meaning.byte byte).toNat = waiting.val / 2 ^ left.val := by
      have : byte.val = high.val % 2 ^ 8 := by rw [h_byte]; exact UScalar.cast_val_eq _ _
      rw [← high_is, ← Nat.mod_eq_of_lt high_small, ← this]; simp [Meaning.byte]
    have rest_is : rest.val = waiting.val % 2 ^ left.val := by rw [h_rest, h_one]
    have again := add_loop_spec entropy1 filled1 rest left all (by omega) (by omega) (by omega)
      (by rw [rest_is]; exact Nat.mod_lt _ positive) (by
        rw [e, split_at, bits_add, rest_is, bits_mod, h_entropy, h_filled, Array.set_val_eq,
          take_set_succ _ _ _ (by simp; omega)]
        generalize List.take filled.val entropy.val = front
        have : Meaning.bytes (front ++ [byte]) = Meaning.bytes front ++ [Meaning.byte byte] := by
          simp [Meaning.bytes]
        rw [this, bitsOfBytes, bitsOfBytes, List.flatMap_append, List.flatMap_singleton, byte_is,
          List.append_assoc])
    apply WP.spec_mono again
    rintro ⟨ entropy2, filled2, rest2, left2 ⟩ ⟨ h1, h2 ⟩
    exact ⟨ by omega, h2 ⟩
  · rename_i done
    have done : count.val ≤ 8 := by simpa using done
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ trivial, some_bit, done, small, e ⟩
termination_by count.val
decreasing_by omega

@[step]
theorem add_spec (r : Reading) (ns : List Nat) (number : Usize) (h : Holds r ns)
    (in_list : number.val < 2048) (more : ns.length < 24) :
    Reading.add r number ⦃ r' => Holds r' (ns ++ [number.val]) ∧ r'.word = r.word ⦄ := by
  unfold Reading.add
  have words := h.words
  have count := h.count
  have few := h.few
  have w_small : r.waiting.val < 2 ^ 8 :=
    h.waiting.trans_le (Nat.pow_le_pow_right (by omega) few)
  simp only [BITS]
  step as ⟨ words1, h_words ⟩
  step as ⟨ shifted, h_shifted ⟩
  step as ⟨ number1, h_number ⟩
  simp only [lift, Std.bind_ok]
  step as ⟨ count1, h_count ⟩
  have s : shifted.val = r.waiting.val * 2 ^ 11 := by
    rw [h_shifted, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega
  have n1 : number1.val = number.val := by
    rw [h_number, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    simp only [UScalarTy.numBits]; omega
  have joined : (shifted ||| number1).val = r.waiting.val * 2 ^ 11 + number.val := by
    rw [UScalar.val_or, s, n1, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
  have loop := add_loop_spec r.entropy r.filled (shifted ||| number1) count1
    ((ns ++ [number.val]).flatMap (bits 11)) (by omega) (by omega) (by omega)
    (by
      rw [joined, h_count, pow_add]
      have := h.waiting
      have : (r.waiting.val + 1) * 2 ^ 11 ≤ 2 ^ r.bits.val * 2 ^ 11 :=
        Nat.mul_le_mul_right _ this
      omega)
    (by
      rw [List.flatMap_append, h.bits, List.flatMap_singleton, joined, h_count]
      rw [bits_add, List.append_assoc]
      congr 2
      · congr 1; omega
      · rw [← bits_mod 11 (r.waiting.val * 2 ^ 11 + number.val)]
        congr 1; omega)
  step with loop as ⟨ entropy2, filled2, waiting2, count2, h1, h2, h3, h4, h5 ⟩
  exact {
    small := by
      intro n hn
      rcases List.mem_append.mp hn with hn | hn
      · exact h.small n hn
      · rw [List.mem_singleton.mp hn]; exact in_list
    words := by simp [h_words, words]
    most := by simp; omega
    count := by simp; omega
    few := h3
    some_bit := fun _ => h2
    waiting := h4
    bits := h5 }

@[step]
theorem end_word_spec (r : Reading) (ns : List Nat) (w : List UInt8) (h : Holds r ns)
    (letters : Letters r.word w) :
    Reading.end_word r ⦃ answer r' =>
      match answer with
      | .Ok _ => ∃ n < 2048, w = wordList[n]! ∧ Holds r' (ns ++ [n]) ∧ r'.word.val = 0
      | .Err _ => w ∉ wordList ∨ ns.length = 24 ⦄ := by
  unfold Reading.end_word
  step as ⟨ o, found ⟩
  rcases o with - | number
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    left
    intro m
    obtain ⟨ i, hi, e ⟩ := List.getElem_of_mem m
    have hi : i < 2048 := by simpa using hi
    refine found i hi ?_
    rw [getElem!_pos _ _ (by simpa using hi)]
    exact (letters_word letters (List.getElem_mem _)).mpr e.symm
  · obtain ⟨ in_list, is_word ⟩ := found
    simp only
    have words := h.words
    have most := h.most
    split
    · rename_i full
      simp only [WP.spec_ok, WP.uncurry'_pair]
      right
      rw [← words, full]; rfl
    · rename_i more
      have more : ns.length ≠ 24 := fun e => more (UScalar.eq_of_val_eq (by rw [words, e]; rfl))
      step with add_spec { r with word := 0#u64 } ns number { h with } in_list (by omega) as
        ⟨ r1, holds, zero ⟩
      exact ⟨ number.val, in_list, (letters_word letters (word_mem in_list)).mp is_word, holds,
        by rw [zero]; rfl ⟩

/-- The bytes `p` have been read: whole words with a space behind each, and the letters of one more. -/
def Read (r : Reading) (p : List UInt8) : Prop :=
  ∃ ns w, p = text ns ++ w ∧ 0x20 ∉ w ∧ Letters r.word w ∧ Holds r ns

/-- These bytes, with a space behind them, are not 24 words of the list or fewer. -/
def NoText (s : List UInt8) : Prop :=
  ∀ ms : List Nat, (∀ m ∈ ms, m < 2048) → ms.length ≤ 24 → s ++ [0x20] ≠ text ms

theorem no_text {r : Reading} {ns : List Nat} {w t : List UInt8} (h : Holds r ns) (hw : 0x20 ∉ w)
    (bad : w ∉ wordList ∨ ns.length = 24) {s : List UInt8}
    (e : s ++ [0x20] = text ns ++ (w ++ 0x20 :: t)) : NoText s := by
  intro ms small most is_text
  obtain ⟨ rest, rfl, h1 ⟩ := text_rest h.small small (e.symm.trans is_text)
  obtain ⟨ m, rest, rfl, h2, - ⟩ := first_word hw (fun n hn => small n (by simp [hn])) h1
  rcases bad with bad | bad
  · exact bad (h2 ▸ word_mem (small m (by simp)))
  · simp at most; omega

theorem letters_none {n : U64} (h : n.val = 0) : Letters n [] := .inl ⟨ by simp, by simp, h ⟩

@[step]
theorem read_loop_spec (iter : core.slice.iter.Iter U8) (r : Reading) (p : List UInt8)
    (before : Read r p) :
    Reading.read_loop iter r ⦃ answer r' =>
      match answer with
      | .Ok _ => Read r' (p ++ Meaning.bytes (iter.slice.val.drop iter.i))
      | .Err _ => NoText (p ++ Meaning.bytes (iter.slice.val.drop iter.i)) ⦄ := by
  obtain ⟨ ns, w, rfl, hw, letters, holds ⟩ := before
  unfold Reading.read_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, h1, h2 ⟩ | ⟨ hge, rfl ⟩
  · simp only
    rw [List.drop_eq_getElem_cons hlt]
    generalize h_byte : iter.slice.val[iter.i] = byte
    have cons : Meaning.bytes (byte :: iter.slice.val.drop (iter.i + 1)) =
      Meaning.byte byte :: Meaning.bytes (iter.slice.val.drop (iter.i + 1)) := rfl
    split
    · rename_i space
      have space : Meaning.byte byte = 0x20 := by rw [space]; rfl
      step with end_word_spec r ns w holds letters as ⟨ answer, r1, h ⟩
      rcases answer with u | err
      · question_mark
        obtain ⟨ n, small, rfl, holds1, zero ⟩ := h
        have again := read_loop_spec iter' r1 (text ns ++ wordList[n]! ++ [0x20])
          ⟨ ns ++ [n], [], by simp [text], by simp, letters_none zero, holds1 ⟩
        rw [h1, h2] at again
        simpa [cons, space] using again
      · question_mark
        simp only [WP.uncurry'_pair]
        refine no_text holds hw h (t := Meaning.bytes (iter.slice.val.drop (iter.i + 1)) ++ [0x20]) ?_
        rw [cons, space]; simp
    · rename_i no_space
      have no_space : Meaning.byte byte ≠ 0x20 := by
        intro e
        apply no_space
        apply UScalar.eq_of_val_eq
        have := congrArg UInt8.toNat e
        simpa [Meaning.byte] using this
      step with letter_spec r byte w letters as ⟨ r1, letters1, same ⟩
      have again := read_loop_spec iter' r1 (text ns ++ (w ++ [Meaning.byte byte]))
        ⟨ ns, _, rfl, by simp [hw, no_space.symm], letters1, by
          rw [same]; exact { holds with } ⟩
      rw [h1, h2] at again
      simpa [cons] using again
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    rw [List.drop_eq_nil_of_le hge]
    exact ⟨ ns, w, by simp [Meaning.bytes], hw, letters, holds ⟩
termination_by iter.slice.val.length - iter.i
decreasing_by all_goals (rw [h1, h2]; omega)

theorem not_allowed {s : List UInt8} (h : NoText s) : ¬ IsSentence s := by
  rintro ⟨ entropy, size, rfl ⟩
  obtain ⟨ k, -, h8, -, len, small, -, cut ⟩ := numbers_spec size
  exact h _ small (by omega) cut

/-- A new reading holds no words. -/
theorem holds_none : Holds
    ⟨ 0#u64, 0#usize, Array.repeat 32#usize 0#u8, 0#usize, 0#u32, 0#u32 ⟩ [] where
  small := by simp
  words := rfl
  most := by simp
  count := rfl
  few := by simp
  some_bit := fun h => absurd rfl h
  waiting := by simp
  bits := by simp [bitsOfBytes, Meaning.bytes, bits]

/-- The words that are held are accepted exactly if BIP-39 has them for some entropy. The bytes are then that
entropy. -/
@[step]
theorem check_end_spec (r : Reading) (ns : List Nat) (holds : Holds r ns) :
    check_end r ⦃ answer =>
      match answer with
      | .Ok _ => Size (Meaning.bytes (r.entropy.val.take r.filled.val)) ∧
          numbers (Meaning.bytes (r.entropy.val.take r.filled.val)) = ns
      | .Err _ => ¬ ∃ entropy, Size entropy ∧ numbers entropy = ns ⦄ := by
  unfold check_end
  have words := holds.words
  have wrong_count (bad : ¬ ∃ k, 4 ≤ k ∧ ns.length = 3 * k) :
      ¬ ∃ entropy, Size entropy ∧ numbers entropy = ns := by
    rintro ⟨ entropy, size, rfl ⟩
    obtain ⟨ k, h4, -, -, len, - ⟩ := numbers_spec size
    exact bad ⟨ k, h4, len ⟩
  split
  · rename_i few
    have few : r.words.val < 12 := by simpa using few
    simp only [WP.spec_ok]
    exact wrong_count (by rintro ⟨ k, h4, len ⟩; omega)
  · rename_i enough
    have enough : 12 ≤ r.words.val := by simpa using enough
    step as ⟨ m, hm ⟩
    split
    · rename_i odd
      have odd : r.words.val % 3 ≠ 0 := fun e => by
        have : m = 0#usize := UScalar.eq_of_val_eq (by rw [hm, e]; rfl)
        simp [this] at odd
      simp only [WP.spec_ok]
      exact wrong_count (by rintro ⟨ k, h4, len ⟩; omega)
    · rename_i three
      have three : r.words.val % 3 = 0 := by
        have : m = 0#usize := UScalar.eq_of_val_eq (by simpa using three)
        rw [← hm, this]; rfl
      obtain ⟨ k, len ⟩ : ∃ k, ns.length = 3 * k := ⟨ ns.length / 3, by omega ⟩
      have most := holds.most
      have count := holds.count
      have few := holds.few
      have some_bit := holds.some_bit (by intro e; rw [e] at words; simp at words; omega)
      have k_bits : r.bits.val = k := by
        have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      have k_bytes : r.filled.val = 4 * k := by omega
      step as ⟨ front, h_front ⟩
      step as ⟨ digest, h_digest ⟩
      step as ⟨ first, h_first ⟩
      step as ⟨ shift, h_shift ⟩
      step as ⟨ x, hx ⟩
      step as ⟨ x1, hx1 ⟩
      have front_is : front.val = r.entropy.val.take r.filled.val := by
        rw [h_front]; simp [List.slice]
      have first_is : first.val = (sha256 (Meaning.bytes front.val))[0]!.toNat := by
        rw [← h_digest, h_first, getElem!_pos _ _ (by simp [Meaning.bytes])]
        simp [Meaning.bytes, Meaning.byte]
      have x_is : x1.val = (sha256 (Meaning.bytes front.val))[0]!.toNat / 2 ^ (8 - k) := by
        have h1 : x.val = first.val / 2 ^ shift.val := by rw [hx, Nat.shiftRight_eq_div_pow]
        have h2 : x1.val = x.val := by
          rw [hx1, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
          have := x.hBounds
          simp only [UScalarTy.numBits] at this ⊢
          omega
        rw [h2, h1, first_is, h_shift, k_bits]
      have exact_if := numbers_iff (entropy := Meaning.bytes front.val) (k := k)
        (x := r.waiting.val) (by omega) (by omega) holds.small
        (by rw [bytes_length, front_is, List.length_take]; simp; omega)
        (by rw [← k_bits]; exact holds.waiting) (by rw [holds.bits, front_is, k_bits])
      rw [← x_is, front_is] at exact_if
      split
      · rename_i differs
        simp only [WP.spec_ok]
        intro allowed
        have : x1 = r.waiting := UScalar.eq_of_val_eq (exact_if.2 allowed).symm
        simp [this] at differs
      · rename_i same
        simp only [WP.spec_ok]
        have : x1 = r.waiting := UScalar.eq_of_val_eq (by simpa using same)
        exact exact_if.1 (by rw [this])

/-- K1, first half: the words are accepted exactly if BIP-39 allows them. -/
@[step]
theorem check_spec (sentence : Slice U8) :
    check sentence ⦃ answer =>
      (answer = .Ok () ∧ IsSentence (Meaning.bytes sentence.val)) ∨
        (∃ e, answer = .Err e) ∧ ¬ IsSentence (Meaning.bytes sentence.val) ⦄ := by
  unfold check Reading.new Reading.read
  simp only [Std.bind_ok]
  step as ⟨ iter, i1, i2 ⟩
  step with read_loop_spec iter _ [] ⟨ [], [], rfl, by simp, letters_none rfl, holds_none ⟩ as
    ⟨ answer, r, h ⟩
  rw [i1, i2, List.nil_append, List.drop_zero] at h
  generalize Meaning.bytes sentence.val = s at h ⊢
  rcases answer with u | err
  swap
  · question_mark
    exact .inr ⟨ ⟨ _, rfl ⟩, not_allowed h ⟩
  question_mark
  obtain ⟨ ns, w, rfl, hw, letters, holds ⟩ := h
  step with end_word_spec r ns w holds letters as ⟨ answer, r1, h ⟩
  rcases answer with u | err
  swap
  · question_mark
    exact .inr ⟨ ⟨ _, rfl ⟩, not_allowed (no_text holds hw h (t := []) (by simp)) ⟩
  question_mark
  obtain ⟨ n, small, rfl, holds, - ⟩ := h
  have cut : text ns ++ wordList[n]! ++ [0x20] = text (ns ++ [n]) := by simp [text]
  generalize text ns ++ wordList[n]! = s at cut ⊢
  generalize ns ++ [n] = ns at holds cut
  have exact_if := sentence_iff holds.small cut
  apply WP.spec_mono (check_end_spec r1 ns holds)
  rintro (u | err) h
  · exact .inl ⟨ rfl, exact_if.mpr ⟨ _, h ⟩ ⟩
  · exact .inr ⟨ ⟨ _, rfl ⟩, fun allowed => h (exact_if.mp allowed) ⟩

@[step]
theorem check_passphrase_loop_spec (iter : core.slice.iter.Iter U8) :
    check_passphrase_loop iter ⦃ answer =>
      (answer = .Ok () ∧ Printable (Meaning.bytes (iter.slice.val.drop iter.i))) ∨
        (∃ e, answer = .Err e) ∧ ¬ Printable (Meaning.bytes (iter.slice.val.drop iter.i)) ⦄ := by
  unfold check_passphrase_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, h1, h2 ⟩ | ⟨ hge, rfl ⟩
  · simp only
    rw [List.drop_eq_getElem_cons hlt]
    generalize iter.slice.val[iter.i] = byte
    have value : (Meaning.byte byte).toNat = byte.val := by simp [Meaning.byte]
    have first (bad : ¬ (0x20 ≤ byte.val ∧ byte.val ≤ 0x7e)) :
        ¬ Printable (Meaning.bytes (byte :: iter.slice.val.drop (iter.i + 1))) := fun all =>
      bad (value ▸ all _ List.mem_cons_self)
    split
    · rename_i low
      have low : byte.val < 32 := by simpa using low
      simp only [WP.spec_ok]
      exact .inr ⟨ ⟨ _, rfl ⟩, first (by omega) ⟩
    · rename_i low
      have low : 32 ≤ byte.val := by simpa using low
      split
      · rename_i high
        have high : 126 < byte.val := by simpa using high
        simp only [WP.spec_ok]
        exact .inr ⟨ ⟨ _, rfl ⟩, first (by omega) ⟩
      · rename_i high
        have high : byte.val ≤ 126 := by simpa using high
        have again := check_passphrase_loop_spec iter'
        rw [h1, h2] at again
        have both : Printable (Meaning.bytes (byte :: iter.slice.val.drop (iter.i + 1))) ↔
            Printable (Meaning.bytes (iter.slice.val.drop (iter.i + 1))) := by
          simp only [Printable, Meaning.bytes, List.map_cons, List.mem_cons, forall_eq_or_imp, value]
          exact ⟨ fun h => h.2, fun h => ⟨ by omega, h ⟩ ⟩
        rw [both]
        exact again
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le hge]
    exact .inl ⟨ trivial, by simp [Printable, Meaning.bytes] ⟩
termination_by iter.slice.val.length - iter.i
decreasing_by rw [h1, h2]; omega

/-- K1. -/
@[step]
theorem seed_from_words_spec (sentence passphrase : Slice U8) :
    seed_from_words sentence passphrase ⦃ answer =>
      match answer with
      | .Ok d => IsSentence (Meaning.bytes sentence.val) ∧ Printable (Meaning.bytes passphrase.val) ∧
          Meaning.bytes d.val = seed (Meaning.bytes sentence.val) (Meaning.bytes passphrase.val)
      | .Err _ => ¬ (IsSentence (Meaning.bytes sentence.val) ∧
          Printable (Meaning.bytes passphrase.val)) ⦄ := by
  unfold seed_from_words check_passphrase
  step as ⟨ r, h ⟩
  rcases h with ⟨ rfl, words ⟩ | ⟨ ⟨ e, rfl ⟩, words ⟩
  swap
  · question_mark
    exact fun h => words h.1
  question_mark
  step as ⟨ iter, i1, i2 ⟩
  step as ⟨ r1, h ⟩
  rw [i1, i2, List.drop_zero] at h
  rcases h with ⟨ rfl, printable ⟩ | ⟨ ⟨ e, rfl ⟩, printable ⟩
  swap
  · question_mark
    exact fun h => printable h.2
  question_mark
  simp only [lift, Std.bind_ok]
  step as ⟨ d, hd ⟩
  refine ⟨ words, printable, ?_ ⟩
  rw [hd, seed, Array.val_to_slice]
  rfl

end Proofs.Seed
