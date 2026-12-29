import OxivaultSigner.Proofs.Shared

/-! # Comparing and inserting BIP-67 compressed public keys -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs shared_script Spec

namespace Proofs.Shared

abbrev PointBytes := Array U8 33#usize
abbrev Points := Array PointBytes 5#usize

private theorem compare_heads (x y : U8) (xs ys : List U8)
    (len : xs.length = ys.length) (ne : x.val ≠ y.val) :
    big (x :: xs) < big (y :: ys) ↔ x.val < y.val := by
  have hx := ofBigEndian_lt (Meaning.bytes xs)
  have hy := ofBigEndian_lt (Meaning.bytes ys)
  rw [bytes_length, len] at hx
  rw [bytes_length] at hy
  change big xs < _ at hx
  change big ys < _ at hy
  rw [big_cons, big_cons, len]
  constructor
  · intro h
    by_contra bad
    have e := Nat.mul_le_mul_right (256 ^ ys.length) (show y.val + 1 ≤ x.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at e
    omega
  · intro less
    have e := Nat.mul_le_mul_right (256 ^ ys.length) (show x.val + 1 ≤ y.val by omega)
    rw [Nat.add_mul, Nat.one_mul] at e
    omega

private theorem less_loop (it : core.ops.range.Range Usize) (x y : PointBytes)
    (last : it.end.val = 33) :
    shared_script.less_loop it x y ⦃ b => b = true ↔
      big (x.val.drop it.start.val) < big (y.val.drop it.start.val) ⦄ := by
  unfold shared_script.less_loop
  step as ⟨o, next, h⟩
  rcases h with ⟨more, rfl, hs, he⟩ | ⟨done, rfl⟩
  · simp only
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    rw [List.drop_eq_getElem_cons (l := x.val) (by simp; omega),
      List.drop_eq_getElem_cons (l := y.val) (by simp; omega), ← ha, ← hb]
    have len : (x.val.drop (it.start.val + 1)).length =
        (y.val.drop (it.start.val + 1)).length := by simp
    split
    · rename_i ne
      rw [compare_heads _ _ _ _ len (by simpa using ne)]
      simp
    · rename_i eq
      have same : a.val = b.val := by simpa using eq
      rw [big_cons, big_cons, len, same, Nat.add_lt_add_iff_left, ← hs]
      exact less_loop next x y (by rw [he, last])
  · simp [List.drop_eq_nil_of_le (show x.val.length ≤ it.start.val by simp; omega),
      List.drop_eq_nil_of_le (show y.val.length ≤ it.start.val by simp; omega)]
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega

/-- Lexicographic byte order on full compressed points is big-endian numeric order. -/
@[step]
theorem less_spec (x y : PointBytes) :
    shared_script.less x y ⦃ r => r = true ↔ big x.val < big y.val ⦄ := by
  simpa [shared_script.less] using less_loop ⟨0#usize, 33#usize⟩ x y rfl

def smaller (x y : PointBytes) : Prop := big x.val < big y.val

private theorem distinct_order (x y : PointBytes)
    (different : Meaning.bytes x.val ≠ Meaning.bytes y.val)
    (h : ¬ big x.val < big y.val) : smaller y x := by
  have ne : big x.val ≠ big y.val := by
    intro eq
    have hx := Derive.bigEndian_of (Meaning.bytes x.val) 33 (by simp [Meaning.bytes])
    have hy := Derive.bigEndian_of (Meaning.bytes y.val) 33 (by simp [Meaning.bytes])
    exact different (hx.symm.trans ((congrArg (bigEndian 33) eq).trans hy))
  exact lt_of_le_of_ne (Nat.le_of_not_gt h) (Ne.symm ne)

private theorem placed (a : Points) (i : Usize) (x : PointBytes) (lt : i.val < 5)
    (sorted : (a.val.take i.val).Pairwise smaller)
    (before : ∀ k ∈ a.val.take i.val, smaller k x) :
    ((a.set i x).val.take (i.val + 1)).Pairwise smaller ∧
    ((a.set i x).val.take (i.val + 1)).Perm (x :: a.val.take i.val) ∧
    (a.set i x).val.drop (i.val+1) = a.val.drop (i.val+1) := by
  rw [Array.set_val_eq, take_set_succ _ _ _ (by simpa using lt),
    List.drop_set_of_lt (by omega)]
  exact ⟨List.pairwise_append.mpr ⟨sorted, by simp, by simpa using before⟩,
    List.perm_append_comm, rfl⟩

private theorem insert_loop (a : Points) (i : Usize) (x : PointBytes) (lt : i.val < 5)
    (sorted : (a.val.take i.val).Pairwise smaller) :
    shared_script.insert_loop a i x ⦃ answer out =>
      match answer with
      | Ok _ => (out.val.take (i.val + 1)).Pairwise smaller ∧
          (out.val.take (i.val + 1)).Perm (x :: a.val.take i.val) ∧
          out.val.drop (i.val+1) = a.val.drop (i.val+1)
      | Err _ => x ∈ a.val.take i.val ⦄ := by
  unfold shared_script.insert_loop
  split
  · rename_i pos
    step as ⟨j, hj⟩
    step as ⟨prev, hp⟩
    have ij : i.val = j.val + 1 := by scalar_tac
    have part : a.val.take i.val = a.val.take j.val ++ [prev] := by
      rw [ij, List.take_succ_eq_append_getElem (by simp; omega), hp]
    have ⟨earlier, _, before⟩ := List.pairwise_append.mp (part ▸ sorted :
      (a.val.take j.val ++ [prev]).Pairwise smaller)
    step as ⟨same, equal⟩
    split
    · rename_i eq
      have e : x = prev := by
        exact Aeneas.Std.Array.ext x prev (bytes_injective.mp (equal.mp eq))
      simp [part, e]
    rename_i ne
    step as ⟨less, hless⟩
    split
    · rename_i yes
      have smallerKey : smaller x prev := hless.mp yes
      step as ⟨updated, hu⟩
      have front : updated.val.take j.val = a.val.take j.val := by
        rw [hu, Array.set_val_eq, List.take_set_of_le (by omega)]
      apply WP.spec_mono (insert_loop updated j x (by omega) (by rw [front]; exact earlier))
      rintro ⟨(_ | e), out⟩ ih
      · simp only [WP.uncurry'_pair] at ih ⊢
        obtain ⟨ordered, perm, tail⟩ := ih
        rw [front] at perm
        rw [← ij, hu, Array.set_val_eq, List.drop_eq_getElem_cons (l := out.val) (by simp; omega),
          List.drop_eq_getElem_cons (l := a.val.set i.val prev) (by simp; omega),
          List.getElem_set_self, List.drop_set_of_lt (by omega)] at tail
        obtain ⟨here, rest⟩ := List.cons.inj tail
        rw [← ij] at ordered perm
        rw [List.take_succ_eq_append_getElem (l := out.val) (by simp; omega), here, part]
        refine ⟨List.pairwise_append.mpr ⟨ordered, by simp, ?_⟩, perm.append_right _, rest⟩
        intro key mem y atY
        obtain rfl := List.mem_singleton.mp atY
        rcases List.mem_cons.mp (perm.mem_iff.mp mem) with rfl | old
        · exact smallerKey
        · exact before _ old _ (by simp)
      · simp only [WP.uncurry'_pair, front] at ih
        exact part.symm ▸ List.mem_append_left _ ih
    · rename_i no
      have last := distinct_order x prev (fun eq => ne (equal.mpr eq)) (mt hless.mpr no)
      step as ⟨out, ho⟩
      rw [ho]
      apply placed a i x lt sorted
      intro k mem
      rw [part] at mem
      rcases List.mem_append.mp mem with old | lastKey
      · exact Nat.lt_trans (before k old prev (by simp)) last
      · obtain rfl := List.mem_singleton.mp lastKey
        exact last
  · rename_i zero
    step as ⟨out, ho⟩
    rw [ho]
    exact placed a i x lt sorted (by simp [show i.val = 0 by scalar_tac])
termination_by i.val
decreasing_by omega

def encoding (k : PointBytes) := Meaning.bytes k.val

/-- A successful insertion keeps the prefix strictly ordered. A refusal witnesses a duplicate. -/
theorem insert_spec (a : Points) (i : Usize) (x : PointBytes) (lt : i.val < 5)
    (sorted : (a.val.take i.val).Pairwise smaller) :
    shared_script.insert a i x ⦃ answer out =>
      match answer with
      | Ok _ => (out.val.take (i.val + 1)).Pairwise smaller ∧
          (out.val.take (i.val + 1)).Perm (x :: a.val.take i.val) ∧
          (encoding x :: (a.val.take i.val).map encoding).Nodup
      | Err _ => encoding x ∈ (a.val.take i.val).map encoding ⦄ := by
  apply WP.spec_mono (insert_loop a i x lt sorted)
  rintro ⟨(_ | e), out⟩ result
  · obtain ⟨ordered, perm, _⟩ := result
    refine ⟨ordered, perm, (perm.map encoding).nodup_iff.mp ?_⟩
    rw [List.Nodup, List.pairwise_map]
    apply ordered.imp
    intro k l less same
    exact Nat.ne_of_lt less (congrArg Spec.ofBigEndian same)
  · exact List.mem_map_of_mem result

/-- A strictly ordered permutation of the compressed children has the exact byte order
used by the specification, independently of the order in the descriptor. -/
theorem sorted_eq (keys : List (List UInt8)) (a : List PointBytes)
    (ordered : a.Pairwise smaller) (perm : (a.map encoding).Perm keys) :
    a.map encoding = keys.mergeSort (fun x y => decide (ofBigEndian x ≤ ofBigEndian y)) := by
  let cmp := fun (x y : List UInt8) => decide (ofBigEndian x ≤ ofBigEndian y)
  have trans : ∀ x y z, cmp x y → cmp y z → cmp x z := by
    simp only [cmp, decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have total : ∀ x y, (cmp x y || cmp y x) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  have sorted := List.pairwise_mergeSort trans total keys
  refine List.Perm.eq_of_pairwise ?_ ?_ sorted (perm.trans (List.mergeSort_perm keys cmp).symm)
  · intro x y hx hy hxy hyx
    have both : ofBigEndian x = ofBigEndian y :=
      Nat.le_antisymm (of_decide_eq_true hxy) (of_decide_eq_true hyx)
    have mem := perm.mem_iff.mpr ((List.mergeSort_perm keys cmp).mem_iff.mp hy)
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp mem
    have hk := Derive.bigEndian_of (encoding k) 33 (by simp [encoding, Meaning.bytes])
    have hl := Derive.bigEndian_of (encoding l) 33 (by simp [encoding, Meaning.bytes])
    rw [both] at hk
    exact hk.symm.trans hl
  · rw [List.pairwise_map]
    apply ordered.imp
    intro x y h
    exact decide_eq_true (Nat.le_of_lt h)

end Proofs.Shared
