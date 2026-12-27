import OxivaultSigner.Generated.Hash
import OxivaultSigner.Proofs.Words
import OxivaultSigner.Proofs.Loops
import OxivaultSigner.Spec.Ripemd160

/-! # One block of RIPEMD-160 -/

open Aeneas Aeneas.Std Result
open Spec (pieces)
open Spec.Ripemd160 (rol Line)
open core_rs.ripemd160

namespace Proofs

/-! ## The block as words -/

@[step]
theorem words_loop_spec (iter : core.ops.range.Range Usize) (block : Array U8 64#usize)
    (x : Array U32 16#usize) (h_end : iter.end.val = 16) (h_start : iter.start.val ≤ 16)
    (done : (words x).take iter.start.val =
      (Spec.Ripemd160.words (Meaning.bytes block.val)).take iter.start.val) :
    core_rs.ripemd160.words_loop iter block x ⦃ x' =>
      words x' = Spec.Ripemd160.words (Meaning.bytes block.val) ⦄ := by
  have len : (Spec.Ripemd160.words (Meaning.bytes block.val)).length = 16 := by
    simp [Spec.Ripemd160.words, pieces, bytes_length]
  unfold core_rs.ripemd160.words_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step*
    rw [a_post, words_set, hs, take_set_succ _ _ _ (by simp; omega), List.take_add_one, done,
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [le_word _ _ _ (by assumption)]
    simp only [Spec.Ripemd160.words, List.getElem_map,
      piece_four _ _ (show iter.start.val < 16 by omega)]
    simp_all [Array.make]
  · simp only [WP.spec_ok]
    have : iter.start.val = 16 := by omega
    rw [this, List.take_of_length_le (by simp), List.take_of_length_le (by omega)] at done
    exact done
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem words_spec (block : Array U8 64#usize) :
    core_rs.ripemd160.words block ⦃ x =>
      words x = Spec.Ripemd160.words (Meaning.bytes block.val) ⦄ := by
  unfold core_rs.ripemd160.words
  exact words_loop_spec _ _ _ rfl (by simp) (by simp)

/-! ## One step -/

theorem rotl (x : BitVec 32) (n : Nat) (h : n < 32) : x.rotateLeft n = rol n x := by
  simp only [BitVec.rotateLeft, BitVec.rotateLeftAux, rol, Nat.mod_eq_of_lt h]

@[step]
theorem f_spec (group : Usize) (x y z : U32) (j : Nat) (hj : j < 80) (h : group.val = j / 16) :
    core_rs.ripemd160.f group x y z ⦃ r =>
      word r = Spec.Ripemd160.f j (word x) (word y) (word z) ⦄ := by
  unfold core_rs.ripemd160.f Spec.Ripemd160.f
  have : j / 16 = 0 ∨ j / 16 = 1 ∨ j / 16 = 2 ∨ j / 16 = 3 ∨ j / 16 = 4 := by omega
  rcases this with e | e | e | e | e <;> rw [h, e] <;>
    simp only [lift, Std.bind_ok, WP.spec_ok, word_xor, word_and, word_or, word_not]
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- Five words as the variables A to E. -/
def line (l : List (BitVec 32)) : Line := ⟨l[0]!, l[1]!, l[2]!, l[3]!, l[4]!⟩

theorem step_ripemd160 (v : Array U32 5#usize) (group : Usize) (x k s : U32) (j : Nat)
    (hj : j < 80) (h : group.val = j / 16) (hs : s.val < 32) :
    core_rs.ripemd160.step v group x k s ⦃ v' => line (words v') =
      Spec.Ripemd160.step (line (words v)) (Spec.Ripemd160.f j) (word x) (word k) s.val ⦄ := by
  unfold core_rs.ripemd160.step
  have get : ∀ i (h : i < 5), (words v)[i]! = word (v.val[i]'(by simpa using h)) :=
    fun i h => words_getElem! v i (by simpa using h)
  have f := fun x y z => f_spec group x y z j hj h
  step*
  simp only [line, get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide),
    get 4 (by decide)]
  have ten : (10#u32).val = 10 := rfl
  simp_all [Spec.Ripemd160.step, words, Array.make, word_add, word_left, rotl]

/-! ## The tables -/

theorem table {n : Usize} {ty : UScalarTy} (a : Array (UScalar ty) n) (l : List Nat)
    (h : a.val.map (·.val) = l) (i : Nat) (hi : i < a.val.length) : a.val[i].val = l[i]! := by
  subst h
  rw [getElem!_pos _ _ (by simpa using hi)]
  simp

theorem r_table : core_rs.ripemd160.R.val.map (·.val) = Spec.Ripemd160.r := by
  simp only [core_rs.ripemd160.R, Array.make]; rfl
theorem r'_table : core_rs.ripemd160.R_PARALLEL.val.map (·.val) = Spec.Ripemd160.r' := by
  simp only [core_rs.ripemd160.R_PARALLEL, Array.make]; rfl
theorem s_table : core_rs.ripemd160.S.val.map (·.val) = Spec.Ripemd160.s := by
  simp only [core_rs.ripemd160.S, Array.make]; rfl
theorem s'_table : core_rs.ripemd160.S_PARALLEL.val.map (·.val) = Spec.Ripemd160.s' := by
  simp only [core_rs.ripemd160.S_PARALLEL, Array.make]; rfl

theorem small_tables : ∀ j < 80, Spec.Ripemd160.r[j]! < 16 ∧ Spec.Ripemd160.r'[j]! < 16 ∧
    Spec.Ripemd160.s[j]! < 32 ∧ Spec.Ripemd160.s'[j]! < 32 := by decide

theorem k_table : ∀ j (h : j < 80), word (core_rs.ripemd160.K.val[j / 16]'(by simp; omega)) =
    Spec.Ripemd160.K j := by
  simp only [core_rs.ripemd160.K, Array.make]
  decide

theorem k'_table : ∀ j (h : j < 80),
    word (core_rs.ripemd160.K_PARALLEL.val[j / 16]'(by simp; omega)) = Spec.Ripemd160.K' j := by
  simp only [core_rs.ripemd160.K_PARALLEL, Array.make]
  decide

/-! ## Both lines -/

/-- One line after `n` steps. -/
def leftLine (X : List (BitVec 32)) (start : Line) (n : Nat) : Line :=
  (List.range n).foldl (init := start) fun v j => Spec.Ripemd160.step v (Spec.Ripemd160.f j)
    X[Spec.Ripemd160.r[j]!]! (Spec.Ripemd160.K j) Spec.Ripemd160.s[j]!

def rightLine (X : List (BitVec 32)) (start : Line) (n : Nat) : Line :=
  (List.range n).foldl (init := start) fun v j =>
    Spec.Ripemd160.step v (Spec.Ripemd160.f (79 - j))
      X[Spec.Ripemd160.r'[j]!]! (Spec.Ripemd160.K' j) Spec.Ripemd160.s'[j]!

theorem compress_lines (h : List (BitVec 32)) (block : List UInt8) :
    Spec.Ripemd160.compress h block =
      let v := leftLine (Spec.Ripemd160.words block) (line h) 80
      let v' := rightLine (Spec.Ripemd160.words block) (line h) 80
      [h[1]! + v.C + v'.D, h[2]! + v.D + v'.E, h[3]! + v.E + v'.A, h[4]! + v.A + v'.B,
        h[0]! + v.B + v'.C] := rfl

theorem lines_spec (iter : core.ops.range.Range Usize) (x : Array U32 16#usize)
    (left right : Array U32 5#usize) (start : Line) (h_end : iter.end.val = 80)
    (h_start : iter.start.val ≤ 80)
    (h_left : line (words left) = leftLine (words x) start iter.start.val)
    (h_right : line (words right) = rightLine (words x) start iter.start.val) :
    Ripemd160.Insts.Oxivault_signer_coreHashCompress64.compress_loop iter x left right
      ⦃ left' right' => line (words left') = leftLine (words x) start 80 ∧
        line (words right') = rightLine (words x) start 80 ⦄ := by
  unfold Ripemd160.Insts.Oxivault_signer_coreHashCompress64.compress_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · have hj : iter.start.val < 80 := by omega
    obtain ⟨ t1, t2, t3, t4 ⟩ := small_tables _ hj
    have v1 := table _ _ r_table iter.start.val (by simpa using hj)
    have v2 := table _ _ r'_table iter.start.val (by simpa using hj)
    have v3 := table _ _ s_table iter.start.val (by simpa using hj)
    have v4 := table _ _ s'_table iter.start.val (by simpa using hj)
    simp only
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    have one := step_ripemd160 left i i2 i3 i4 iter.start.val hj hi (by simp_all)
    step with one as ⟨ left1, l1 ⟩
    step as ⟨ i5, hi5 ⟩
    step as ⟨ i6, hi6 ⟩
    step as ⟨ i7, hi7 ⟩
    step as ⟨ i8, hi8 ⟩
    step as ⟨ i9, hi9 ⟩
    have two := step_ripemd160 right i5 i7 i8 i9 (79 - iter.start.val) (by omega) (by omega)
      (by simp_all)
    step with two as ⟨ right1, r1 ⟩
    refine lines_spec _ _ _ _ start (by rw [he, h_end]) (by omega) ?_ ?_
    · rw [l1, hs, leftLine, List.range_succ, List.foldl_append, ← leftLine, ← h_left,
        List.foldl_cons, List.foldl_nil, ← k_table _ hj, ← v1, ← v3, words_getElem! _ _ (by
          have : x.val.length = 16 := by simp
          omega)]
      simp_all
    · rw [r1, hs, rightLine, List.range_succ, List.foldl_append, ← rightLine, ← h_right,
        List.foldl_cons, List.foldl_nil, ← k'_table _ hj, ← v2, ← v4, words_getElem! _ _ (by
          have : x.val.length = 16 := by simp
          omega)]
      simp_all
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    have : iter.start.val = 80 := by omega
    rw [this] at h_left h_right
    exact ⟨ h_left, h_right ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem compress_ripemd160 (self : Ripemd160) (block : Array U8 64#usize) :
    Ripemd160.Insts.Oxivault_signer_coreHashCompress64.compress self block ⦃ self' =>
      words self'.h = Spec.Ripemd160.compress (words self.h) (Meaning.bytes block.val) ⦄ := by
  unfold Ripemd160.Insts.Oxivault_signer_coreHashCompress64.compress
  step as ⟨ x, hx ⟩
  have both := lines_spec { start := 0#usize, «end» := 80#usize } x self.h self.h
    (line (words self.h)) rfl (by simp) rfl rfl
  step with both as ⟨ left, right, hl, hr ⟩
  step*
  have get : ∀ (v : Array U32 5#usize) i (h : i < 5),
      (words v)[i]! = word (v.val[i]'(by simpa using h)) :=
    fun v i h => words_getElem! v i (by simpa using h)
  rw [compress_lines, ← hx]
  rw [← hl, ← hr]
  clear hl hr both
  simp only [line, get _ 0 (by decide), get _ 1 (by decide), get _ 2 (by decide),
    get _ 3 (by decide), get _ 4 (by decide)]
  simp_all [words, Array.make, word_add]

/-! ## The digest -/

theorem le_bytes_of_word (x : U32) (y : Array U8 4#usize)
    (h : y.val = x.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) :
    Meaning.bytes y.val = Spec.littleEndian 4 (word x).toNat := by
  rw [h, ← toLE 4 rfl, Meaning.bytes, List.map_map]
  rfl

@[step]
theorem to_bytes_loop_ripemd160 (iter : core.ops.range.Range Usize) (self : Ripemd160)
    (bytes : Array U8 20#usize) (h_end : iter.end.val = 5) (h_start : iter.start.val ≤ 5)
    (done : Meaning.bytes (bytes.val.take (4 * iter.start.val)) =
      ((words self.h).take iter.start.val).flatMap fun w => Spec.littleEndian 4 w.toNat) :
    core_rs.ripemd160.Ripemd160.to_bytes_loop iter self bytes ⦃ bytes' =>
      Meaning.bytes bytes'.val = (words self.h).flatMap fun w => Spec.littleEndian 4 w.toNat ⦄ := by
  unfold core_rs.ripemd160.Ripemd160.to_bytes_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step*
    · have four := le_bytes_of_word _ _ word_post
      rw [hs, show 4 * (iter.start.val + 1) = 4 * iter.start.val + 1 + 1 + 1 + 1 by omega, a_post,
        bytes3_post, bytes2_post, bytes1_post]
      simp only [Array.set_val_eq, i9_post, i7_post, i5_post, i3_post]
      rw [take_set_succ _ _ _ (by simp; omega), take_set_succ _ _ _ (by simp; omega),
        take_set_succ _ _ _ (by simp; omega), take_set_succ _ _ _ (by simp; omega),
        List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.flatMap_append, ← done]
      simp only [Meaning.bytes, List.map_append, List.append_assoc, List.append_cancel_left_eq]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        words_getElem, ← i1_post, ← four, i2_post, i4_post, i6_post, i8_post]
      obtain ⟨ b0, b1, b2, b3, hw ⟩ := four_items word
      simp [hw, Meaning.bytes]
  · simp only [WP.spec_ok]
    have : iter.start.val = 5 := by omega
    rw [this, List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at done
    exact done
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem to_bytes_ripemd160 (self : Ripemd160) :
    core_rs.ripemd160.Ripemd160.to_bytes self ⦃ bytes =>
      Meaning.bytes bytes.val = (words self.h).flatMap fun w => Spec.littleEndian 4 w.toNat ⦄ := by
  unfold core_rs.ripemd160.Ripemd160.to_bytes
  exact to_bytes_loop_ripemd160 _ _ _ rfl (by simp) (by simp [Meaning.bytes])

end Proofs
