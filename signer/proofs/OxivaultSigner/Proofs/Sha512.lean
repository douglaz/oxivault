import OxivaultSigner.Generated.Hash
import OxivaultSigner.Proofs.Words
import OxivaultSigner.Proofs.Loops
import OxivaultSigner.Spec.Sha512

/-!
# One block of SHA-512

The proof has the shape of the one for SHA-256, with longer words and more rounds.
-/

open Aeneas Aeneas.Std Result
open Spec (pieces)
open Spec.Sha512
open core_rs.sha512

namespace Proofs.Long

/-! ## Functions on words -/

theorem rotr (x : BitVec 64) (n : Nat) (h : n < 64) : x.rotateRight n = ROTR n x := by
  simp only [BitVec.rotateRight, BitVec.rotateRightAux, ROTR, Nat.mod_eq_of_lt h]

@[step]
theorem ch_spec (x y z : U64) : ch x y z ⦃ r => word r = Ch (word x) (word y) (word z) ⦄ := by
  simp [ch, Ch, lift, word_xor, word_and, word_not]

@[step]
theorem maj_spec (x y z : U64) : maj x y z ⦃ r => word r = Maj (word x) (word y) (word z) ⦄ := by
  simp [maj, Maj, lift, word_xor, word_and]

@[step]
theorem big_sigma_0_spec (x : U64) : big_sigma_0 x ⦃ r => word r = bigSigma0 (word x) ⦄ := by
  simp [big_sigma_0, bigSigma0, lift, word_xor, word_right, rotr]

@[step]
theorem big_sigma_1_spec (x : U64) : big_sigma_1 x ⦃ r => word r = bigSigma1 (word x) ⦄ := by
  simp [big_sigma_1, bigSigma1, lift, word_xor, word_right, rotr]

@[step]
theorem small_sigma_0_spec (x : U64) :
    small_sigma_0 x ⦃ r => word r = smallSigma0 (word x) ⦄ := by
  unfold small_sigma_0
  step*
  have h2 : word i2 = word i ^^^ word i1 := i2_post1
  have h3 : word i3 = word x >>> 7 := i3_post1
  simp only [word_xor, h2, h3, i_post, i1_post, word_right, smallSigma0, SHR]
  rw [rotr _ _ (by decide), rotr _ _ (by decide)]
  rfl

@[step]
theorem small_sigma_1_spec (x : U64) :
    small_sigma_1 x ⦃ r => word r = smallSigma1 (word x) ⦄ := by
  unfold small_sigma_1
  step*
  have h2 : word i2 = word i ^^^ word i1 := i2_post1
  have h3 : word i3 = word x >>> 6 := i3_post1
  simp only [word_xor, h2, h3, i_post, i1_post, word_right, smallSigma1, SHR]
  rw [rotr _ _ (by decide), rotr _ _ (by decide)]
  rfl

/-! ## Step 1: the schedule -/

@[step]
theorem schedule_loop0_spec (iter : core.ops.range.Range Usize) (block : Array U8 128#usize)
    (w : Array U64 80#usize) (h_end : iter.end.val = 16) (h_start : iter.start.val ≤ 16)
    (done : (words w).take iter.start.val =
      (Spec.Sha512.words (Meaning.bytes block.val)).take iter.start.val) :
    schedule_loop0 iter block w ⦃ w' =>
      (words w').take 16 = Spec.Sha512.words (Meaning.bytes block.val) ⦄ := by
  have len : (Spec.Sha512.words (Meaning.bytes block.val)).length = 16 := by
    simp [Spec.Sha512.words, pieces, bytes_length]
  unfold schedule_loop0
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step*
    rw [a_post, words_set, hs, take_set_succ _ _ _ (by simp; omega), List.take_add_one, done,
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [be_word _ _ _ (by assumption)]
    simp only [Spec.Sha512.words, List.getElem_map, piece_eight _ _ (show iter.start.val < 16 by omega)]
    simp_all [Array.make]
  · simp only [WP.spec_ok]
    have : iter.start.val = 16 := by omega
    rw [this] at done
    rw [done, List.take_of_length_le (by omega)]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

/-- The schedule after `n` words were added to the first 16. -/
def partSchedule (block : List UInt8) (n : Nat) : List Word :=
  (List.range' 16 n).foldl (init := Spec.Sha512.words block) fun W t =>
    W ++ [smallSigma1 W[t - 2]! + W[t - 7]! + smallSigma0 W[t - 15]! + W[t - 16]!]

theorem partSchedule_succ (block : List UInt8) (n : Nat) : partSchedule block (n + 1) =
    partSchedule block n ++ [smallSigma1 (partSchedule block n)[16 + n - 2]! +
      (partSchedule block n)[16 + n - 7]! + smallSigma0 (partSchedule block n)[16 + n - 15]! +
      (partSchedule block n)[16 + n - 16]!] := by
  simp only [partSchedule, List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]

@[step]
theorem schedule_loop1_spec (iter : core.ops.range.Range Usize) (w : Array U64 80#usize)
    (block : List UInt8) (h_end : iter.end.val = 80) (low : 16 ≤ iter.start.val)
    (h_start : iter.start.val ≤ 80)
    (done : (words w).take iter.start.val = partSchedule block (iter.start.val - 16)) :
    schedule_loop1 iter w ⦃ w' => words w' = Spec.Sha512.schedule block ⦄ := by
  unfold schedule_loop1
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · obtain ⟨ n, hn ⟩ : ∃ n, iter.start.val = 16 + n := ⟨ iter.start.val - 16, by omega ⟩
    have earlier : ∀ k, k < iter.start.val →
        (partSchedule block n)[k]! = (words w)[k]! := by
      intro k hk
      rw [show n = iter.start.val - 16 by omega, ← done,
        getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega), List.getElem_take]
    simp only
    step*
    case block => exact block
    · rw [a_post, words_set, hs, take_set_succ _ _ _ (by simp; omega), done,
        show iter.start.val + 1 - 16 = n + 1 by omega, partSchedule_succ,
        show iter.start.val - 16 = n by omega, earlier _ (by omega), earlier _ (by omega),
        earlier _ (by omega), earlier _ (by omega)]
      rw [words_getElem! _ _ (by simp; omega), words_getElem! _ _ (by simp; omega),
        words_getElem! _ _ (by simp; omega), words_getElem! _ _ (by simp; omega)]
      simp_all [word_add]
    · assumption
  · simp only [WP.spec_ok]
    have : iter.start.val = 80 := by omega
    rw [this, List.take_of_length_le (by simp)] at done
    rw [done]
    rfl
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem schedule_spec (block : Array U8 128#usize) :
    core_rs.sha512.schedule block ⦃ w =>
      words w = Spec.Sha512.schedule (Meaning.bytes block.val) ⦄ := by
  unfold core_rs.sha512.schedule
  step as ⟨ w, h ⟩
  · simp
  exact schedule_loop1_spec _ _ _ rfl (le_refl _) (by decide) h

/-! ## Step 3: the rounds -/

/-- Eight words as the working variables a to h. -/
def working (l : List Word) : Working := ⟨l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!⟩

@[step]
theorem round_spec (v : Array U64 8#usize) (k w : U64) :
    core_rs.sha512.round v k w ⦃ v' =>
      working (words v') = Spec.Sha512.round (working (words v)) (word k) (word w) ⦄ := by
  unfold core_rs.sha512.round
  have get : ∀ i (h : i < 8), (words v)[i]! = word (v.val[i]'(by simpa using h)) :=
    fun i h => words_getElem! v i (by simpa using h)
  step*
  simp only [working, get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide),
    get 4 (by decide), get 5 (by decide), get 6 (by decide), get 7 (by decide)]
  simp_all [Spec.Sha512.round, words, Array.make, word_add]

theorem k_words : words core_rs.sha512.K = Spec.Sha512.K := by
  simp only [core_rs.sha512.K, words, Array.make]
  rfl

@[step]
theorem rounds_spec (iter : core.ops.range.Range Usize) (w : Array U64 80#usize)
    (v : Array U64 8#usize) (start : Working) (h_end : iter.end.val = 80)
    (h_start : iter.start.val ≤ 80)
    (done : working (words v) = (List.range iter.start.val).foldl (init := start) fun v t =>
      Spec.Sha512.round v Spec.Sha512.K[t]! (words w)[t]!) :
    Sha512.Insts.Oxivault_signer_coreHashCompress128.compress_loop0 iter w v ⦃ v' =>
      working (words v') = (List.range 80).foldl (init := start) fun v t =>
        Spec.Sha512.round v Spec.Sha512.K[t]! (words w)[t]! ⦄ := by
  unfold Sha512.Insts.Oxivault_signer_coreHashCompress128.compress_loop0
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ k, hk ⟩
    step as ⟨ x, hx ⟩
    step as ⟨ v1, h1 ⟩
    refine rounds_spec _ _ _ start (by rw [he, h_end]) (by omega) ?_
    · rw [h1, hs, List.range_succ, List.foldl_append, ← done, List.foldl_cons, List.foldl_nil,
        ← k_words, words_getElem! _ _ (by simp; omega), words_getElem! _ _ (by simp; omega), hk, hx]
  · simp only [WP.spec_ok]
    have : iter.start.val = 80 := by omega
    rw [done, this]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

/-! ## Step 4: the sums -/

@[step]
theorem sums_spec (iter : core.ops.range.Range Usize) (h v : Array U64 8#usize) (first : List Word)
    (h_len : first.length = 8) (h_end : iter.end.val = 8) (h_start : iter.start.val ≤ 8)
    (done : words h = (List.zipWith (· + ·) first (words v)).take iter.start.val ++
      first.drop iter.start.val) :
    Sha512.Insts.Oxivault_signer_coreHashCompress128.compress_loop1 iter h v ⦃ h' =>
      words h' = List.zipWith (· + ·) first (words v) ⦄ := by
  unfold Sha512.Insts.Oxivault_signer_coreHashCompress128.compress_loop1
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ x, hx ⟩
    step as ⟨ y, hy ⟩
    step as ⟨ z, hz ⟩
    step as ⟨ h1, h_h1 ⟩
    refine sums_spec _ _ _ first h_len (by rw [he, h_end]) (by omega) ?_
    · have h8 : (words v).length = 8 := by simp
      have get := mix_get (· + ·) first (words v) iter.start.val (by omega) (by omega)
      rw [← done, List.getElem?_eq_getElem (by simp; omega), words_getElem, ← hx] at get
      rw [h_h1, words_set, hs, ← mix_set _ _ _ _ (by omega) (by omega), ← done, words_getElem,
        ← Option.some.inj get, ← hy]
      rw [hz, word_add]
  · simp only [WP.spec_ok]
    have : iter.start.val = 8 := by omega
    rw [done, this]
    simp [h_len]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

/-! ## The whole block -/

theorem zip_working (l m : List Word) (hl : l.length = 8) (hm : m.length = 8) :
    List.zipWith (· + ·) l m = [l[0]! + (working m).a, l[1]! + (working m).b,
      l[2]! + (working m).c, l[3]! + (working m).d, l[4]! + (working m).e, l[5]! + (working m).f,
      l[6]! + (working m).g, l[7]! + (working m).h] := by
  match l, m, hl, hm with
  | [_, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _], _, _ => rfl

theorem compress_sha512 (self : Sha512) (block : Array U8 128#usize) :
    Sha512.Insts.Oxivault_signer_coreHashCompress128.compress self block ⦃ self' =>
      words self'.h = Spec.Sha512.compress (words self.h) (Meaning.bytes block.val) ⦄ := by
  unfold Sha512.Insts.Oxivault_signer_coreHashCompress128.compress
  step as ⟨ w, hw ⟩
  have rounds := rounds_spec { start := 0#usize, «end» := 80#usize } w self.h
    (working (words self.h)) rfl (by simp) (by simp)
  step with rounds as ⟨ v, hv ⟩
  have sums := sums_spec { start := 0#usize, «end» := 8#usize } self.h v (words self.h)
    (by simp) rfl (by simp) (by simp)
  step with sums as ⟨ h, hh ⟩
  rw [hh, Spec.Sha512.compress, ← hw]
  exact (zip_working _ _ (by simp) (by simp)).trans (by rw [hv]; rfl)

/-! ## The digest -/

theorem be_bytes (x : U64) (y : Array U8 8#usize)
    (h : y.val = x.bv.toBEBytes.map (@UScalar.mk UScalarTy.U8)) :
    Meaning.bytes y.val = Spec.bigEndian 8 (word x).toNat := by
  rw [h, Spec.bigEndian, ← toLE 8 rfl, ← List.map_reverse, Meaning.bytes, List.map_map]
  rfl

/-- Copying `new` behind the first `n` items makes them one longer. -/
theorem take_setSlice {α : Type} (l new : List α) (n : Nat) (h : n + new.length ≤ l.length) :
    (l.setSlice! n new).take (n + new.length) = l.take n ++ new := by
  simp only [List.setSlice!]
  rw [show min new.length (l.length - n) = new.length by omega, List.take_length,
    List.take_append_of_le_length (by simp; omega)]
  exact List.take_of_length_le (by simp)

@[step]
theorem to_bytes_loop_spec (iter : core.ops.range.Range Usize) (self : Sha512)
    (bytes : Array U8 64#usize) (h_end : iter.end.val = 8) (h_start : iter.start.val ≤ 8)
    (done : Meaning.bytes (bytes.val.take (8 * iter.start.val)) =
      ((words self.h).take iter.start.val).flatMap fun w => Spec.bigEndian 8 w.toNat) :
    core_rs.sha512.Sha512.to_bytes_loop iter self bytes ⦃ bytes' =>
      Meaning.bytes bytes'.val = (words self.h).flatMap fun w => Spec.bigEndian 8 w.toNat ⦄ := by
  unfold core_rs.sha512.Sha512.to_bytes_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ first, h_first ⟩
    step as ⟨ last, h_last ⟩
    step as ⟨ part, back, h_part, h_len, h_back ⟩
    step as ⟨ w, h_w ⟩
    step as ⟨ eight, h_eight ⟩
    simp only [lift, Std.bind_ok]
    have e1 : part.len = eight.to_slice.len := by scalar_tac
    simp only [core.slice.Slice.copy_from_slice, e1, ite_true, Std.bind_ok]
    refine to_bytes_loop_spec _ _ _ (by rw [he, h_end]) (by omega) ?_
    have size : eight.to_slice.val.length = 8 := by simp
    have whole := take_setSlice bytes.val eight.to_slice.val (8 * iter.start.val)
      (by rw [size]; simp; omega)
    rw [size] at whole
    rw [h_back, hs, show 8 * (iter.start.val + 1) = 8 * iter.start.val + 8 by omega]
    rw [h_first, whole, Array.val_to_slice, Meaning.bytes, List.map_append]
    refine (congrArg₂ (· ++ ·) done (be_bytes w eight h_eight)).trans ?_
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.flatMap_append]
    simp [words_getElem, h_w]
  · simp only [WP.spec_ok]
    have : iter.start.val = 8 := by omega
    rw [this, List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at done
    exact done
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem to_bytes_sha512 (self : Sha512) :
    core_rs.sha512.Sha512.to_bytes self ⦃ bytes =>
      Meaning.bytes bytes.val = (words self.h).flatMap fun w => Spec.bigEndian 8 w.toNat ⦄ := by
  unfold core_rs.sha512.Sha512.to_bytes
  exact to_bytes_loop_spec _ _ _ rfl (by simp) (by simp [Meaning.bytes])

end Proofs.Long
