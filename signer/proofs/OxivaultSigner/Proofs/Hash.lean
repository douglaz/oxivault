import OxivaultSigner.Proofs.Sha256
import OxivaultSigner.Proofs.Sha512
import OxivaultSigner.Proofs.Ripemd160

/-!
# Messages of any length

A hasher that has taken in a message holds the hash value of its whole blocks, and the bytes left
over. Padding is taking in more bytes.
-/

open Aeneas Aeneas.Std Result
open Spec (pieces)
open core_rs.hash

namespace Proofs

/-! ## Whole blocks -/

theorem pieces_append {α : Type} (n : Nat) (hn : 0 < n) (a b : List α) (ha : n ∣ a.length)
    (hb : b.length = n) : pieces n (a ++ b) = pieces n a ++ [b] := by
  obtain ⟨ k, hk ⟩ := ha
  have h1 : (a ++ b).length / n = k + 1 := by
    rw [List.length_append, hk, hb, Nat.mul_add_div hn, Nat.div_self hn]
  have h2 : a.length / n = k := by rw [hk, Nat.mul_div_cancel_left _ hn]
  simp only [pieces, h1, h2, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i + 1 ≤ k := List.mem_range.mp hi
    have := Nat.mul_le_mul_left n hi
    rw [Nat.mul_add] at this
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · rw [← hk, List.drop_left, List.take_of_length_le (by omega)]

/-! ## One hash function -/

/-- How a hash function's Rust state and block step match a specification. -/
structure Follows {C V : Type} {B : Usize} (inst : Compress C B) (value : C → V)
    (step : V → List UInt8 → V) : Prop where
  compress : ∀ c (block : Array U8 B),
    inst.compress c block ⦃ c' => value c' = step (value c) (Meaning.bytes block.val) ⦄

variable {C V : Type} {B : Usize} {inst : Compress C B} {value : C → V}
  {step : V → List UInt8 → V} {initial : V}

/-- The hasher has taken in exactly `message`. -/
def Absorbed (value : C → V) (step : V → List UInt8 → V) (initial : V) (h : Hasher C B)
    (message : List UInt8) : Prop :=
  ∃ blocks rest, message = blocks ++ rest ∧ B.val ∣ blocks.length ∧ rest.length = h.filled.val ∧
    h.filled.val < B.val ∧ value h.state = (pieces B.val blocks).foldl step initial ∧
    Meaning.bytes (h.block.val.take h.filled.val) = rest

theorem absorbed_new (inst : Compress C B) (c : C) (some_room : 0 < B.val) (h : value c = initial) :
    Hasher.new inst c ⦃ h => Absorbed value step initial h [] ∧ h.length.val = 0 ⦄ := by
  simp only [Hasher.new, WP.spec_ok]
  exact ⟨ ⟨ [], [], rfl, by simp, rfl, by simpa using some_room, by simpa [pieces] using h, rfl ⟩,
    rfl ⟩

theorem push_byte_spec (f : Follows inst value step) (h : Hasher C B) (b : U8)
    (message : List UInt8) (before : Absorbed value step initial h message) :
    Hasher.push inst h b ⦃ h' =>
      Absorbed value step initial h' (message ++ [Meaning.byte b]) ∧ h'.length = h.length ⦄ := by
  obtain ⟨ blocks, rest, rfl, whole, len, room, state, left ⟩ := before
  unfold Hasher.push
  step as ⟨ old, back, h_old, h_back ⟩
  step as ⟨ filled, h_filled ⟩
  simp only [h_back]
  generalize h_block : h.block.set h.filled b = block
  have now : Meaning.bytes (block.val.take (h.filled.val + 1)) = rest ++ [Meaning.byte b] := by
    rw [← h_block, Array.set_val_eq, take_set_succ _ _ _ (by simp; omega), ← left]
    simp [Meaning.bytes]
  split
  · rename_i full
    have full : filled.val = B.val := by rw [full]
    have one := f.compress h.state block
    step with one as ⟨ c, hc ⟩
    have all : Meaning.bytes block.val = rest ++ [Meaning.byte b] := by
      rw [← now, List.take_of_length_le (by simp; omega)]
    have size : (rest ++ [Meaning.byte b]).length = B.val := by simp; omega
    refine ⟨ blocks ++ (rest ++ [Meaning.byte b]), [], by simp, ?_, rfl,
      by simp only [UScalar.ofNatCore_val_eq]; omega, ?_, rfl ⟩
    · rw [List.length_append, size]; exact Nat.dvd_add whole (Nat.dvd_refl _)
    · rw [pieces_append _ (by omega) _ _ whole size, List.foldl_append, ← state,
        List.foldl_cons, List.foldl_nil, hc, all]
  · rename_i full
    have full : filled.val ≠ B.val := fun e => full (UScalar.eq_of_val_eq e)
    simp only [WP.spec_ok]
    refine ⟨ ⟨ blocks, rest ++ [Meaning.byte b], by simp, whole, by simp; omega, ?_, state, ?_ ⟩,
      trivial ⟩
    · show filled.val < B.val
      omega
    · show Meaning.bytes (block.val.take filled.val) = _
      rw [h_filled]; exact now

/-- The next item of a slice. -/
@[step]
theorem next_item_spec {T : Type} (iter : core.slice.iter.Iter T) :
    core.slice.iter.IteratorSliceIter.next iter ⦃ o iter' =>
      (∃ h : iter.i < iter.slice.val.length, o = some iter.slice.val[iter.i] ∧
        iter'.slice = iter.slice ∧ iter'.i = iter.i + 1) ∨
      (iter.slice.val.length ≤ iter.i ∧ o = none) ⦄ := by
  unfold core.slice.iter.IteratorSliceIter.next
  split
  · rename_i h
    have h : iter.i < iter.slice.val.length := by simpa using h
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact .inl ⟨ h, rfl, trivial, trivial ⟩
  · rename_i h
    have h : iter.slice.val.length ≤ iter.i := by simpa using h
    simp [h]

theorem update_loop_spec (f : Follows inst value step) (iter : core.slice.iter.Iter U8)
    (h : Hasher C B) (message : List UInt8) (before : Absorbed value step initial h message) :
    Hasher.update_loop inst iter h ⦃ h' =>
      Absorbed value step initial h' (message ++ Meaning.bytes (iter.slice.val.drop iter.i)) ∧
        h'.length = h.length ⦄ := by
  unfold Hasher.update_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, h1, h2 ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with push_byte_spec f h _ message before as ⟨ h1', a1, b1 ⟩
    have := update_loop_spec f iter' h1' _ a1
    rw [h1, h2, List.append_assoc, b1] at this
    rw [List.drop_eq_getElem_cons hlt]
    exact this
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le hge]
    simpa [Meaning.bytes] using before
termination_by iter.slice.val.length - iter.i
decreasing_by rw [h1, h2]; omega

/-- Takes in more of the message. -/
theorem update_spec (f : Follows inst value step) (h : Hasher C B) (bytes : Slice U8)
    (message : List UInt8) (before : Absorbed value step initial h message)
    (length : h.length.val = message.length % 2 ^ 128) :
    Hasher.update inst h bytes ⦃ h' =>
      Absorbed value step initial h' (message ++ Meaning.bytes bytes.val) ∧
        h'.length.val = (message ++ Meaning.bytes bytes.val).length % 2 ^ 128 ⦄ := by
  unfold Hasher.update
  step as ⟨ iter, h1, h2 ⟩
  step with update_loop_spec f iter h message before as ⟨ h', a, b ⟩
  step as ⟨ more, h_more ⟩
  step as ⟨ n, hn ⟩
  refine ⟨ by simpa [h1, h2, Absorbed] using a, ?_ ⟩
  have : n.val = (h.length.val + bytes.val.length) % 2 ^ 128 := by
    have fits : bytes.val.length % 2 ^ 128 = bytes.val.length :=
      Nat.mod_eq_of_lt (by
        have := bytes.property
        simp only [Usize.max, Usize.numBits, UScalarTy.numBits] at this
        rcases System.Platform.numBits_eq with e | e <;> rw [e] at this <;> omega)
    rw [hn, b, core.num.U128.wrapping_add_val_eq, h_more, UScalar.cast_val_eq]
    simp only [Slice.len_val, UScalar.size, UScalarTy.numBits, Slice.length]
    rw [fits]
  rw [this, length, List.length_append, bytes_length]
  omega

/-- The length in bits, as the standards write it. -/
theorem bits_spec (inst : Compress C B) (h : Hasher C B) (message : List UInt8)
    (length : h.length.val = message.length % 2 ^ 128) :
    Hasher.bits inst h ⦃ n => n.val = 8 * message.length % 2 ^ 128 ⦄ := by
  unfold Hasher.bits
  simp only [WP.spec_ok]
  have : (core.num.U128.wrapping_mul h.length 8#u128).val = h.length.val * 8 % 2 ^ 128 := by
    exact BitVec.toNat_mul _ _
  rw [this, length]
  omega

/-! ## Padding -/

/-- The sizes of a block and of the length at its end, in the two families of hash functions. -/
def Sizes (B length : Nat) : Prop := B = 64 ∧ length = 8 ∨ B = 128 ∧ length = 16

theorem another_zero {B L n filled : Nat} (sizes : Sizes B L) (len : filled = n % B)
    (more : filled ≠ B - L) :
    (2 * B - L - n % B) % B = (2 * B - L - (n + 1) % B) % B + 1 := by
  rcases sizes with ⟨ rfl, rfl ⟩ | ⟨ rfl, rfl ⟩ <;> omega

theorem no_more_zeros {B L n filled : Nat} (sizes : Sizes B L) (len : filled = n % B)
    (done : filled = B - L) : (2 * B - L - n % B) % B = 0 := by
  rcases sizes with ⟨ rfl, rfl ⟩ | ⟨ rfl, rfl ⟩ <;> omega

theorem zeros_after_one {B L : Nat} (sizes : Sizes B L) (n : Nat) :
    (2 * B - L - (n + 1) % B) % B = (2 * B - L - 1 - n % B) % B := by
  rcases sizes with ⟨ rfl, rfl ⟩ | ⟨ rfl, rfl ⟩ <;> omega

theorem padded_whole {B L : Nat} (sizes : Sizes B L) (n : Nat) :
    (n + 1 + (2 * B - L - (n + 1) % B) % B + L) % B = 0 := by
  rcases sizes with ⟨ rfl, rfl ⟩ | ⟨ rfl, rfl ⟩ <;> omega

theorem absorbed_length {h : Hasher C B} {message : List UInt8}
    (a : Absorbed value step initial h message) : h.filled.val = message.length % B.val := by
  obtain ⟨ blocks, rest, rfl, ⟨ k, hk ⟩, len, room, -, - ⟩ := a
  rw [List.length_append, hk, Nat.mul_add_mod, len, Nat.mod_eq_of_lt room]

theorem zeros_spec (f : Follows inst value step) (h : Hasher C B) (length : Slice U8)
    (sizes : Sizes B.val length.val.length) (message : List UInt8)
    (before : Absorbed value step initial h message) :
    Hasher.pad_loop0 inst h length ⦃ state block filled total => Absorbed value step initial
      { state := state, block := block, filled := filled, length := total }
      (message ++ List.replicate
        ((2 * B.val - length.val.length - message.length % B.val) % B.val) 0) ⦄ := by
  have len := absorbed_length before
  unfold Hasher.pad_loop0
  step as ⟨ place, h_place ⟩
  · rcases sizes with ⟨ e, e' ⟩ | ⟨ e, e' ⟩ <;> scalar_tac
  have h_place : place.val = B.val - length.val.length := by simpa using h_place
  split
  · rename_i more
    have more : h.filled.val ≠ B.val - length.val.length := fun e => by
      have : h.filled = place := UScalar.eq_of_val_eq (by omega)
      simp [this] at more
    step with push_byte_spec f h _ message before as ⟨ h1, a1, b1 ⟩
    have := zeros_spec f h1 length sizes _ a1
    rw [another_zero sizes len more, List.replicate_succ]
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      Nat.zero_add] at this
    simpa [Meaning.byte] using this
  · rename_i done
    have done : h.filled.val = B.val - length.val.length := by simp_all
    simp only [WP.spec_ok, WP.uncurry'_pair]
    rw [no_more_zeros sizes len done]
    simpa using before
termination_by (2 * B.val - length.val.length - message.length % B.val) % B.val
decreasing_by
  rw [another_zero sizes len more]
  simp

theorem length_spec (f : Follows inst value step) (iter : core.slice.iter.Iter U8)
    (h : Hasher C B) (message : List UInt8) (before : Absorbed value step initial h message) :
    Hasher.pad_loop1 inst iter h ⦃ h' =>
      Absorbed value step initial h' (message ++ Meaning.bytes (iter.slice.val.drop iter.i)) ⦄ := by
  unfold Hasher.pad_loop1
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, h1, h2 ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with push_byte_spec f h _ message before as ⟨ h1', a1, b1 ⟩
    have := length_spec f iter' h1' _ a1
    rw [h1, h2, List.append_assoc] at this
    rw [List.drop_eq_getElem_cons hlt]
    exact this
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le hge]
    simpa [Meaning.bytes] using before
termination_by iter.slice.val.length - iter.i
decreasing_by rw [h1, h2]; omega

theorem pad_spec (f : Follows inst value step) (h : Hasher C B) (length : Slice U8)
    (message : List UInt8) (before : Absorbed value step initial h message)
    (sizes : Sizes B.val length.val.length) :
    Hasher.pad inst h length ⦃ h' => value h'.state = (pieces B.val (message ++ [0x80] ++
      List.replicate ((2 * B.val - length.val.length - 1 - message.length % B.val) % B.val) 0 ++
        Meaning.bytes length.val)).foldl step initial ⦄ := by
  unfold Hasher.pad
  step with push_byte_spec f h _ message before as ⟨ h1, a1, b1 ⟩
  step with zeros_spec f h1 length sizes _ a1 as ⟨ c, block, filled, bits, a2 ⟩
  step as ⟨ iter, i1, i2 ⟩
  have last := length_spec f iter _ _ a2
  apply WP.spec_mono last
  rintro h3 a3
  have len := absorbed_length a3
  obtain ⟨ blocks, rest, e, whole, l1, room, state, - ⟩ := a3
  have zero : h3.filled.val = 0 := by
    rw [len, i1, i2]
    simp only [List.length_append, List.length_replicate, bytes_length, List.drop_zero,
      List.length_cons, List.length_nil, Nat.zero_add]
    exact padded_whole sizes _
  have : rest = [] := List.length_eq_zero_iff.mp (by omega)
  rw [this, List.append_nil] at e
  rw [state, ← e, i1, i2]
  simp only [List.length_append, List.length_cons, List.length_nil, List.drop_zero, Nat.zero_add]
  rw [zeros_after_one sizes]
  rfl

/-! ## SHA-256 -/

abbrev shaCompress := core_rs.sha256.Sha256.Insts.Oxivault_signer_coreHashCompress64

theorem follows_sha256 :
    Follows shaCompress (fun c => words c.h) Spec.Sha256.compress := ⟨ compress_sha256 ⟩

/-- A SHA-256 hasher that has taken in exactly `message`. -/
def Hashing (h : Hasher core_rs.sha256.Sha256 64#usize) (message : List UInt8) : Prop :=
  Absorbed (fun c => words c.h) Spec.Sha256.compress Spec.Sha256.initial h message ∧
    h.length.val = message.length % 2 ^ 128

theorem sha_initial : words core_rs.sha256.INITIAL = Spec.Sha256.initial := by
  simp only [core_rs.sha256.INITIAL, words, Array.make]; rfl

@[step]
theorem new_sha_state : core_rs.sha256.Sha256.new ⦃ c => words c.h = Spec.Sha256.initial ⦄ := by
  simp [core_rs.sha256.Sha256.new, sha_initial]

@[step]
theorem new_hashing (c : core_rs.sha256.Sha256) (h : words c.h = Spec.Sha256.initial) :
    Hasher.new shaCompress c ⦃ h => Hashing h [] ⦄ :=
  WP.spec_mono (absorbed_new shaCompress c (by decide) h) fun _ ⟨ a, b ⟩ => ⟨ a, by simp [b] ⟩

@[step]
theorem update_hashing (h : Hasher core_rs.sha256.Sha256 64#usize) (bytes : Slice U8)
    (message : List UInt8) (before : Hashing h message) :
    Hasher.update shaCompress h bytes ⦃ h' => Hashing h' (message ++ Meaning.bytes bytes.val) ⦄ :=
  update_spec follows_sha256 h bytes message before.1 before.2

theorem littleEndian_mod (count n : Nat) :
    Spec.littleEndian count (n % 256 ^ count) = Spec.littleEndian count n := by
  induction count generalizing n with
  | zero => rfl
  | succ count ih =>
    simp only [Spec.littleEndian, List.cons.injEq]
    constructor
    · rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left _ (pow_succ 256 count).symm)]
    · rw [← ih (n / 256), pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]

/-- The low 64 bits of a length are its value modulo 2^64. -/
theorem low_length (n : U128) (length : Nat) (h : n.val = 8 * length % 2 ^ 128) :
    (UScalar.cast .U64 n).bv.toNat = 8 * length % 256 ^ 8 := by
  have : (UScalar.cast .U64 n).val = n.val % 2 ^ 64 := UScalar.cast_val_eq _ _
  rw [UScalar.bv_toNat, this, h]
  omega

@[step]
theorem finish_spec_sha (h : Hasher core_rs.sha256.Sha256 64#usize) (message : List UInt8)
    (before : Hashing h message) :
    HasherSha25664.finish h ⦃ d => Meaning.bytes d.val = Spec.sha256 message ⦄ := by
  unfold HasherSha25664.finish
  step with bits_spec _ h message before.2 as ⟨ n, hn ⟩
  step as ⟨ low, h_low ⟩
  step as ⟨ a, ha ⟩
  step as ⟨ s, hs ⟩
  have len : s.val.length = 8 := by simp [hs]
  step with pad_spec follows_sha256 h s message before.1 (.inl ⟨ rfl, len ⟩) as ⟨ h1, h_h1 ⟩
  step as ⟨ d, hd ⟩
  have length_bytes : Meaning.bytes s.val = Spec.bigEndian 8 (8 * message.length) := by
    rw [hs, Array.val_to_slice, ha, h_low, Spec.bigEndian, ← littleEndian_mod, ← low_length n _ hn,
      ← toLE 8 rfl, ← List.map_reverse, Meaning.bytes, List.map_map]
    rfl
  rw [hd, h_h1, length_bytes, len]
  rfl

@[step]
theorem sha256_spec (message : Slice U8) :
    core_rs.hash.sha256 message ⦃ d =>
      Meaning.bytes d.val = Spec.sha256 (Meaning.bytes message.val) ⦄ := by
  unfold core_rs.hash.sha256
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  step with update_hashing h message [] hh as ⟨ h1, h_h1 ⟩
  exact finish_spec_sha _ _ h_h1

@[step]
theorem finish_twice_spec (h : Hasher core_rs.sha256.Sha256 64#usize) (message : List UInt8)
    (before : Hashing h message) :
    HasherSha25664.finish_twice h ⦃ d => Meaning.bytes d.val = Spec.hash256 message ⦄ := by
  unfold HasherSha25664.finish_twice
  step with finish_spec_sha h message before as ⟨ d, hd ⟩
  step as ⟨ s, hs ⟩
  step as ⟨ e, he ⟩
  rw [he, hs, Array.val_to_slice, hd]
  rfl

@[step]
theorem hash256_spec (message : Slice U8) :
    core_rs.hash.hash256 message ⦃ d =>
      Meaning.bytes d.val = Spec.hash256 (Meaning.bytes message.val) ⦄ := by
  unfold core_rs.hash.hash256
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  step with update_hashing h message [] hh as ⟨ h1, h_h1 ⟩
  exact finish_twice_spec _ _ h_h1

theorem flatMap_length {α : Type} (l : List α) (f : α → List UInt8) (n : Nat)
    (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring

theorem foldl_keeps {α β : Type} (P : α → Prop) (f : α → β → α) (keep : ∀ a b, P (f a b))
    (l : List β) (a : α) (h : P a) : P (l.foldl f a) := by
  induction l generalizing a with
  | nil => exact h
  | cons b l ih => exact ih _ (keep a b)

@[simp] theorem sha256_length (message : List UInt8) : (Spec.sha256 message).length = 32 := by
  have h : ((pieces 64 (Spec.Sha256.pad message)).foldl Spec.Sha256.compress
      Spec.Sha256.initial).length = 8 :=
    foldl_keeps (fun l : List (BitVec 32) => l.length = 8) _ (fun _ _ => rfl) _ _ rfl
  rw [Spec.sha256, flatMap_length _ _ 4 (by simp), h]

@[simp] theorem hash256_length (message : List UInt8) : (Spec.hash256 message).length = 32 :=
  sha256_length _

@[simp] theorem ripemd160_length (message : List UInt8) :
    (Spec.ripemd160 message).length = 20 := by
  have h : ((pieces 64 (Spec.Ripemd160.pad message)).foldl Spec.Ripemd160.compress
      Spec.Ripemd160.initial).length = 5 :=
    foldl_keeps (fun l : List (BitVec 32) => l.length = 5) _ (fun _ _ => rfl) _ _ rfl
  rw [Spec.ripemd160, flatMap_length _ _ 4 (by simp), h]

@[simp] theorem hash160_length (message : List UInt8) : (Spec.hash160 message).length = 20 :=
  ripemd160_length _

/-! ## RIPEMD-160 -/

theorem follows_ripemd160 :
    Follows core_rs.ripemd160.Ripemd160.Insts.Oxivault_signer_coreHashCompress64
      (fun c => words c.h) Spec.Ripemd160.compress := ⟨ compress_ripemd160 ⟩

theorem ripemd_initial : words core_rs.ripemd160.INITIAL = Spec.Ripemd160.initial := by
  simp only [core_rs.ripemd160.INITIAL, words, Array.make]; rfl

@[step]
theorem ripemd160_spec (message : Slice U8) :
    core_rs.hash.ripemd160 message ⦃ d =>
      Meaning.bytes d.val = Spec.ripemd160 (Meaning.bytes message.val) ⦄ := by
  unfold core_rs.hash.ripemd160 core_rs.ripemd160.Ripemd160.new
  simp only [Std.bind_ok]
  have new := absorbed_new (value := fun c => words c.h) (step := Spec.Ripemd160.compress) (initial := Spec.Ripemd160.initial)
    core_rs.ripemd160.Ripemd160.Insts.Oxivault_signer_coreHashCompress64
    { h := core_rs.ripemd160.INITIAL } (by decide) ripemd_initial
  step with new as ⟨ h, a, b ⟩
  step with update_spec follows_ripemd160 h message [] a (by simp [b]) as ⟨ h1, a1, b1 ⟩
  step with bits_spec _ h1 _ b1 as ⟨ n, hn ⟩
  step as ⟨ low, h_low ⟩
  step as ⟨ l, hl ⟩
  step as ⟨ s, hs ⟩
  have len : s.val.length = 8 := by simp [hs]
  step with pad_spec follows_ripemd160 h1 s _ a1 (.inl ⟨ rfl, len ⟩) as ⟨ h2, h_h2 ⟩
  step as ⟨ d, hd ⟩
  have length_bytes : Meaning.bytes s.val =
      Spec.littleEndian 8 (8 * ([] ++ Meaning.bytes message.val).length) := by
    rw [hs, Array.val_to_slice, hl, h_low, ← littleEndian_mod, ← low_length n _ hn,
      ← toLE 8 rfl, Meaning.bytes, List.map_map]
    rfl
  rw [hd, h_h2, length_bytes, len]
  rfl

@[step]
theorem hash160_spec (message : Slice U8) :
    core_rs.hash.hash160 message ⦃ d =>
      Meaning.bytes d.val = Spec.hash160 (Meaning.bytes message.val) ⦄ := by
  unfold core_rs.hash.hash160
  step as ⟨ d, hd ⟩
  step as ⟨ s, hs ⟩
  step as ⟨ e, he ⟩
  rw [he, hs, Array.val_to_slice, hd]
  rfl

/-! ## SHA-512 -/

abbrev longCompress := core_rs.sha512.Sha512.Insts.Oxivault_signer_coreHashCompress128

theorem follows_sha512 :
    Follows longCompress (fun c => Long.words c.h) Spec.Sha512.compress := ⟨ Long.compress_sha512 ⟩

/-- A SHA-512 hasher that has taken in exactly `message`. -/
def HashingLong (h : Hasher core_rs.sha512.Sha512 128#usize) (message : List UInt8) : Prop :=
  Absorbed (fun c => Long.words c.h) Spec.Sha512.compress Spec.Sha512.initial h message ∧
    h.length.val = message.length % 2 ^ 128

theorem long_initial : Long.words core_rs.sha512.INITIAL = Spec.Sha512.initial := by
  simp only [core_rs.sha512.INITIAL, Long.words, Array.make]; rfl

@[step]
theorem new_long_state :
    core_rs.sha512.Sha512.new ⦃ c => Long.words c.h = Spec.Sha512.initial ⦄ := by
  simp [core_rs.sha512.Sha512.new, long_initial]

@[step]
theorem new_hashing_long (c : core_rs.sha512.Sha512) (h : Long.words c.h = Spec.Sha512.initial) :
    Hasher.new longCompress c ⦃ h => HashingLong h [] ⦄ :=
  WP.spec_mono (absorbed_new longCompress c (by decide) h) fun _ ⟨ a, b ⟩ => ⟨ a, by simp [b] ⟩

@[step]
theorem update_hashing_long (h : Hasher core_rs.sha512.Sha512 128#usize) (bytes : Slice U8)
    (message : List UInt8) (before : HashingLong h message) :
    Hasher.update longCompress h bytes ⦃ h' =>
      HashingLong h' (message ++ Meaning.bytes bytes.val) ⦄ :=
  update_spec follows_sha512 h bytes message before.1 before.2

@[step]
theorem finish_long (h : Hasher core_rs.sha512.Sha512 128#usize) (message : List UInt8)
    (before : HashingLong h message) :
    HasherSha512128.finish h ⦃ d => Meaning.bytes d.val = Spec.sha512 message ⦄ := by
  unfold HasherSha512128.finish
  step with bits_spec _ h message before.2 as ⟨ n, hn ⟩
  step as ⟨ a, ha ⟩
  step as ⟨ s, hs ⟩
  have len : s.val.length = 16 := by simp [hs]
  step with pad_spec follows_sha512 h s message before.1 (.inr ⟨ rfl, len ⟩) as ⟨ h1, h_h1 ⟩
  step as ⟨ d, hd ⟩
  have length_bytes : Meaning.bytes s.val = Spec.bigEndian 16 (8 * message.length) := by
    rw [hs, Array.val_to_slice, ha, Spec.bigEndian, ← littleEndian_mod,
      show 256 ^ 16 = 2 ^ 128 by rfl, ← hn, ← UScalar.bv_toNat, ← toLE 16 rfl, ← List.map_reverse,
      Meaning.bytes, List.map_map]
    rfl
  rw [hd, h_h1, length_bytes, len]
  rfl

@[step]
theorem sha512_spec (message : Slice U8) :
    core_rs.hash.sha512 message ⦃ d =>
      Meaning.bytes d.val = Spec.sha512 (Meaning.bytes message.val) ⦄ := by
  unfold core_rs.hash.sha512
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  step with update_hashing_long h message [] hh as ⟨ h1, h_h1 ⟩
  exact finish_long _ _ h_h1

@[simp] theorem sha512_length (message : List UInt8) : (Spec.sha512 message).length = 64 := by
  have h : ((pieces 128 (Spec.Sha512.pad message)).foldl Spec.Sha512.compress
      Spec.Sha512.initial).length = 8 :=
    foldl_keeps (fun l : List (BitVec 64) => l.length = 8) _ (fun _ _ => rfl) _ _ rfl
  rw [Spec.sha512, flatMap_length _ _ 8 (by simp), h]

end Proofs
