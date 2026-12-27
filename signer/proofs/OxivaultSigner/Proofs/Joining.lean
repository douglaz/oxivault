import OxivaultSigner.Proofs.Bbqr

/-! # Joining parts -/

open Aeneas Aeneas.Std Result
open core_rs.bbqr (Encoding)
open core_rs.joining (Joiner)

namespace Proofs.Codes

/-! ## The loops -/

theorem set_get {α : Type} [Inhabited α] (l : List α) (i k : Nat) (x : α) (h : i < l.length) :
    (l.set i x)[k]! = if k = i then x else l[k]! := by
  by_cases lt : k < l.length
  · rw [getElem!_pos (l.set i x) k (by simpa using lt), List.getElem_set, getElem!_pos l k lt]
    simp [eq_comm]
  · rw [ite_eq_right (by omega), getElem!_neg (l.set i x) k (by simpa using lt), getElem!_neg l k lt]

variable {encoding : Encoding} {data : Slice U8} {d : List UInt8}

theorem put_loop_spec (iter : core.ops.range.Range Usize) (bytes : Array U8 262144#usize)
    (place : Usize) (h : Meaning.bytes data.val = (e encoding).write d)
    (short : data.val.length ≤ 4296) (hend : iter.end.val ≤ d.length)
    (room : place.val + iter.end.val ≤ 262144) :
    core_rs.joining.put_loop iter bytes place encoding data ⦃ a =>
      (∀ k, k < place.val + iter.start.val ∨ place.val + iter.end.val ≤ k → a.val[k]! = bytes.val[k]!) ∧
      ∀ k, iter.start.val ≤ k → k < iter.end.val → Meaning.byte a.val[place.val + k]! = d[k]! ⦄ := by
  unfold core_rs.joining.put_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with data_byte_spec encoding data iter.start d h short (by omega) as ⟨ b, hb ⟩
    step as ⟨ at', h1 ⟩
    step as ⟨ a, ha ⟩
    have len : bytes.val.length = 262144 := by simp
    have get (k : Nat) : a.val[k]! = if k = place.val + iter.start.val then b else bytes.val[k]! := by
      rw [ha, Array.set_val_eq, h1, set_get _ _ _ _ (by omega)]
    apply WP.spec_mono (put_loop_spec iter' a place h short (by rw [he]; exact hend)
      (by rw [he]; exact room))
    rintro r ⟨ h2, h3 ⟩
    rw [hs, he] at h2 h3
    constructor
    · intro k hk
      rw [h2 k (by omega), get, ite_eq_right (by omega)]
    · intro k ge lt
      rcases Nat.eq_or_lt_of_le ge with rfl | ge
      · rw [h2 _ (by omega), get, ite_eq_left rfl, hb]
      · exact h3 k ge lt
  · simp only [WP.spec_ok]
    exact ⟨ fun _ _ => trivial, fun k _ _ => by omega ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem bring_loop_spec (iter : core.ops.range.Range Usize) (bytes : Array U8 262144#usize)
    (place : Usize) (behind : iter.end.val ≤ place.val) (room : place.val + iter.end.val ≤ 262144) :
    core_rs.joining.bring_loop iter bytes place ⦃ a =>
      (∀ k, k < place.val + iter.start.val ∨ place.val + iter.end.val ≤ k → a.val[k]! = bytes.val[k]!) ∧
      ∀ k, iter.start.val ≤ k → k < iter.end.val → a.val[place.val + k]! = bytes.val[k]! ⦄ := by
  unfold core_rs.joining.bring_loop
  have len : bytes.val.length = 262144 := by simp
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ b, hb ⟩
    step as ⟨ at', h1 ⟩
    step as ⟨ a, ha ⟩
    have hb : b = bytes.val[iter.start.val]! := by rw [getElem!_pos bytes.val _ (by omega)]; exact hb
    have get (k : Nat) : a.val[k]! = if k = place.val + iter.start.val then b else bytes.val[k]! := by
      rw [ha, Array.set_val_eq, h1, set_get _ _ _ _ (by omega)]
    apply WP.spec_mono (bring_loop_spec iter' a place (by rw [he]; exact behind)
      (by rw [he]; exact room))
    rintro r ⟨ h2, h3 ⟩
    rw [hs, he] at h2 h3
    constructor
    · intro k hk
      rw [h2 k (by omega), get, ite_eq_right (by omega)]
    · intro k ge lt
      rcases Nat.eq_or_lt_of_le ge with rfl | ge
      · rw [h2 _ (by omega), get, ite_eq_left rfl, hb]
      · rw [h3 k ge lt, get, ite_eq_right (by omega)]
  · simp only [WP.spec_ok]
    exact ⟨ fun _ _ => trivial, fun k _ _ => by omega ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem is_there_loop_spec (iter : core.ops.range.Range Usize) (bytes : Array U8 262144#usize)
    (place : Usize) (same : Bool) (h : Meaning.bytes data.val = (e encoding).write d)
    (short : data.val.length ≤ 4296) (hend : iter.end.val ≤ d.length)
    (room : place.val + iter.end.val ≤ 262144) :
    core_rs.joining.is_there_loop iter bytes place encoding data same ⦃ r =>
      r = true ↔ same = true ∧ ∀ k, iter.start.val ≤ k → k < iter.end.val →
        Meaning.byte bytes.val[place.val + k]! = d[k]! ⦄ := by
  unfold core_rs.joining.is_there_loop
  have len : bytes.val.length = 262144 := by simp
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ at', h1 ⟩
    step as ⟨ x, hx ⟩
    step with data_byte_spec encoding data iter.start d h short (by omega) as ⟨ b, hb ⟩
    have hx : x = bytes.val[place.val + iter.start.val]! := by
      rw [getElem!_pos bytes.val _ (by omega), hx]; simp [h1]
    have split_here (p : Nat → Prop) : (∀ k, iter.start.val ≤ k → k < iter.end.val → p k) ↔
        p iter.start.val ∧ ∀ k, iter'.start.val ≤ k → k < iter'.end.val → p k := by
      rw [hs, he]
      constructor
      · exact fun h => ⟨ h _ le_rfl (by omega), fun k a b => h k (by omega) b ⟩
      · rintro ⟨ h1, h2 ⟩ k a b
        rcases Nat.eq_or_lt_of_le a with rfl | a
        · exact h1
        · exact h2 k a b
    split
    · rename_i differ
      apply WP.spec_mono (is_there_loop_spec iter' bytes place false h short (by rw [he]; exact hend)
        (by rw [he]; exact room))
      intro r hr
      rw [hr, split_here, ← hx, ← hb]
      have : Meaning.byte x ≠ Meaning.byte b := fun h' => bne_iff_ne.mp differ
        (UScalar.eq_of_val_eq (by rw [← byte_toNat, h', byte_toNat]))
      simp [this]
    · rename_i equal
      apply WP.spec_mono (is_there_loop_spec iter' bytes place same h short (by rw [he]; exact hend)
        (by rw [he]; exact room))
      intro r hr
      rw [hr, split_here, ← hx, ← hb]
      have : x = b := not_not.mp (fun h => equal (bne_iff_ne.mpr h))
      simp [this]
  · simp only [WP.spec_ok]
    exact ⟨ fun h => ⟨ h, fun k _ _ => by omega ⟩, fun h => h.1 ⟩
termination_by iter.end.val - iter.start.val
decreasing_by all_goals rw [he, hs]; omega

theorem missing_loop_spec (iter : core.ops.range.Range Usize) (seen : Array Bool 1295#usize)
    (missing : Usize) (hend : iter.end.val ≤ 1295) (few : missing.val ≤ iter.start.val) :
    core_rs.joining.Joiner.missing_loop iter seen missing ⦃ r => r.val = 0 ↔ missing.val = 0 ∧
        ∀ k, iter.start.val ≤ k → k < iter.end.val → seen.val[k]! = true ⦄ := by
  unfold core_rs.joining.Joiner.missing_loop
  have len : seen.val.length = 1295 := by simp
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ b, hb ⟩
    have hb : b = seen.val[iter.start.val]! := by rw [getElem!_pos seen.val _ (by omega)]; exact hb
    have split_here (p : Nat → Prop) : (∀ k, iter.start.val ≤ k → k < iter.end.val → p k) ↔
        p iter.start.val ∧ ∀ k, iter'.start.val ≤ k → k < iter'.end.val → p k := by
      rw [hs, he]
      constructor
      · exact fun h => ⟨ h _ le_rfl (by omega), fun k a b => h k (by omega) b ⟩
      · rintro ⟨ h1, h2 ⟩ k a b
        rcases Nat.eq_or_lt_of_le a with rfl | a
        · exact h1
        · exact h2 k a b
    split
    · rename_i yes
      apply WP.spec_mono (missing_loop_spec iter' seen missing (by rw [he]; exact hend) (by omega))
      intro r hr
      rw [hr, split_here, ← hb]
      simp [yes]
    · rename_i no
      step as ⟨ m, hm ⟩
      apply WP.spec_mono (missing_loop_spec iter' seen m (by rw [he]; exact hend) (by omega))
      intro r hr
      rw [hr, split_here, ← hb]
      simp [no, hm]
  · simp only [WP.spec_ok]
    exact ⟨ fun h => ⟨ h, fun k _ _ => by omega ⟩, fun h => h.1 ⟩
termination_by iter.end.val - iter.start.val
decreasing_by all_goals rw [he, hs]; omega

/-! ## What a joiner holds -/

/-- The parts that are here, by their positions. -/
abbrev Parts := Nat → Option (List UInt8)

structure Keeps (j : Joiner) (parts : Parts) : Prop where
  few : j.total.val ≤ 1295
  flags : ∀ i < 1295, j.seen.val[i]! = (parts i).isSome
  within : ∀ i d, parts i = some d → i < j.total.val
  filled : ∀ i d, parts i = some d → d ≠ []
  inner : ∀ i d, parts i = some d → i + 1 < j.total.val → d.length = j.size.val
  runt : ∀ i d, parts i = some d → i + 1 = j.total.val → d.length = j.last.val
  no_inner : j.size.val ≠ 0 → ∃ i d, i + 1 < j.total.val ∧ parts i = some d
  no_runt : j.last.val ≠ 0 → ∃ i d, i + 1 = j.total.val ∧ parts i = some d
  shorter : j.size.val ≠ 0 → j.last.val ≤ j.size.val
  room : j.total.val * j.size.val ≤ 262144
  small : j.last.val ≤ 2685
  there : ∀ i d, parts i = some d → ∀ k < d.length,
    Meaning.byte j.bytes.val[i * j.size.val + k]! = d[k]!
  begun : j.total.val ≠ 0 → ∃ i d, parts i = some d

/-- What a new part has to be like. -/
structure Suits (j : Joiner) (parts : Parts) (encoding : Spec.Encoding) (total i : Nat)
    (d : List UInt8) : Prop where
  few : total ≤ 1295
  within : i < total
  filled : d ≠ []
  same_file : j.total.val ≠ 0 → j.total.val = total ∧ e j.encoding = encoding
  inner : i + 1 < total → (j.size.val ≠ 0 → d.length = j.size.val) ∧ j.last.val ≤ d.length ∧
    d.length ≤ 262144 / total
  runt : i + 1 = total → (j.last.val ≠ 0 → d.length = j.last.val) ∧
    (j.size.val ≠ 0 → d.length ≤ j.size.val)

theorem empty_keeps {j : Joiner} (h1 : j.total.val = 0) (h2 : j.size.val = 0) (h3 : j.last.val = 0)
    (h4 : ∀ i < 1295, j.seen.val[i]! = false) : Keeps j fun _ => none := by
  constructor <;> simp_all

/-- Nothing is here before the first part. -/
theorem nothing_yet {j : Joiner} {parts : Parts} (h : Keeps j parts) (empty : j.total.val = 0)
    (i : Nat) : parts i = none := by
  cases e : parts i with
  | none => rfl
  | some d => have := h.within i d e; omega

theorem place_in_front {i i' n k : Nat} (lt : i < i') (h : k < n) : i * n + k < i' * n := by
  have : (i + 1) * n ≤ i' * n := Nat.mul_le_mul_right n lt
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The memory `a` holds the old parts where they belong as soon as the new one is known. Then each part
but the last one has `size` bytes, and the last one has `last`. -/
structure Ready (parts : Parts) (total i new : Nat) (a : Array U8 262144#usize) (size last : Usize) :
    Prop where
  inner : ∀ i d, parts i = some d → i + 1 < total → d.length = size.val
  runt : ∀ i d, parts i = some d → i + 1 = total → d.length = last.val
  new_inner : i + 1 < total → new = size.val
  new_runt : i + 1 = total → new = last.val
  no_inner : size.val ≠ 0 → i + 1 < total ∨ ∃ i d, i + 1 < total ∧ parts i = some d
  no_runt : last.val ≠ 0 → i + 1 = total ∨ ∃ i d, i + 1 = total ∧ parts i = some d
  shorter : size.val ≠ 0 → last.val ≤ size.val
  room : total * size.val ≤ 262144
  small : last.val ≤ 2685
  there : ∀ i d, parts i = some d → ∀ k < d.length, Meaning.byte a.val[i * size.val + k]! = d[k]!

theorem keeps_put {j : Joiner} {parts : Parts} {total i size last : Usize} {encoding : Encoding}
    {a a' : Array U8 262144#usize} {seen : Array Bool 1295#usize} (h : Keeps j parts)
    (r : Ready parts total.val i.val d.length a size last) (few : total.val ≤ 1295)
    (within : i.val < total.val) (filled : d ≠ []) (new : parts i.val = none)
    (same_total : ∀ i d', parts i = some d' → i < total.val)
    (seen_is : seen.val = j.seen.val.set i.val true)
    (rest : ∀ k, k < i.val * size.val ∨ i.val * size.val + d.length ≤ k → a'.val[k]! = a.val[k]!)
    (written : ∀ k < d.length, Meaning.byte a'.val[i.val * size.val + k]! = d[k]!) :
    Keeps { bytes := a', seen, encoding, total, size, last }
      (Function.update parts i.val (some d)) := by
  have seen_len : j.seen.val.length = 1295 := by simp
  -- A part is the new one, or it was here.
  have cases_ {i' : Nat} {d' : List UInt8} (h : Function.update parts i.val (some d) i' = some d') :
      i' = i.val ∧ d' = d ∨ i' ≠ i.val ∧ parts i' = some d' := by
    by_cases same : i' = i.val
    · subst same; simp at h; exact .inl ⟨ rfl, h.symm ⟩
    · rw [Function.update_of_ne same] at h; exact .inr ⟨ same, h ⟩
  have old {i' : Nat} {d' : List UInt8} (h : parts i' = some d') :
      Function.update parts i.val (some d) i' = some d' := by
    rw [Function.update_of_ne (by rintro rfl; simp [new] at h)]; exact h
  have now : Function.update parts i.val (some d) i.val = some d := Function.update_self ..
  constructor
  · exact few
  · intro k lt
    simp only [seen_is]
    rw [set_get _ _ _ _ (by omega)]
    by_cases same : k = i.val
    · subst same; simp
    · rw [ite_eq_right same, Function.update_of_ne same]; exact h.flags k lt
  · intro i' d' h'
    rcases cases_ h' with ⟨ rfl, rfl ⟩ | ⟨ -, h' ⟩
    · exact within
    · exact same_total _ _ h'
  · intro i' d' h'
    rcases cases_ h' with ⟨ rfl, rfl ⟩ | ⟨ -, h' ⟩
    · exact filled
    · exact h.filled _ _ h'
  · intro i' d' h' lt
    rcases cases_ h' with ⟨ rfl, rfl ⟩ | ⟨ -, h' ⟩
    · exact r.new_inner lt
    · exact r.inner _ _ h' lt
  · intro i' d' h' lt
    rcases cases_ h' with ⟨ rfl, rfl ⟩ | ⟨ -, h' ⟩
    · exact r.new_runt lt
    · exact r.runt _ _ h' lt
  · intro some
    rcases r.no_inner some with lt | ⟨ i', d', lt, h' ⟩
    · exact ⟨ _, _, lt, now ⟩
    · exact ⟨ _, _, lt, old h' ⟩
  · intro some
    rcases r.no_runt some with lt | ⟨ i', d', lt, h' ⟩
    · exact ⟨ _, _, lt, now ⟩
    · exact ⟨ _, _, lt, old h' ⟩
  · exact r.shorter
  · exact r.room
  · exact r.small
  · intro i' d' h' k lt
    rcases cases_ h' with ⟨ rfl, rfl ⟩ | ⟨ other, h' ⟩
    · exact written k lt
    · show Meaning.byte a'.val[i' * size.val + k]! = d'[k]!
      rw [rest, r.there _ _ h' k lt]
      rcases Nat.lt_or_gt_of_ne other with before | behind
      · have := r.inner _ _ h' (by omega)
        exact .inl (place_in_front before (by omega))
      · have := r.new_inner (by have := same_total _ _ h'; omega)
        have : (i.val + 1) * size.val ≤ i' * size.val := Nat.mul_le_mul_right _ behind
        rw [Nat.add_mul, Nat.one_mul] at this
        exact .inr (by omega)
  · exact fun _ => ⟨ _, _, now ⟩

theorem take_spec {j : Joiner} {parts : Parts} {header : core_rs.bbqr.Header} {size : Usize}
    (h : Keeps j parts) (s : Suits j parts (e header.encoding) header.total.val header.index.val d)
    (new : parts header.index.val = none)
    (text : Meaning.bytes data.val = (e header.encoding).write d) (short : data.val.length ≤ 4296)
    (len : d.length = size.val) (small : size.val ≤ 2685) :
    Joiner.take j header data size ⦃ j' => Keeps j' (Function.update parts header.index.val (some d)) ∧
      j'.total = header.total ∧ j'.encoding = header.encoding ⦄ := by
  have pos : 0 < size.val := by rw [← len]; exact List.length_pos_iff.mpr s.filled
  have total_of {i d'} (h' : parts i = some d') : j.total.val = header.total.val :=
    (s.same_file (by have := h.within i d' h'; omega)).1
  have within := s.within
  have few := s.few
  have seen_len : j.seen.val.length = 1295 := by simp
  unfold Joiner.take
  step as ⟨ i1, h1 ⟩
  have ready : (if i1 = header.total then ok (j.bytes, j.size, size) else (do
      let a1 ← if j.size = 0#usize then (do
          let i3 ← header.total - 1#usize
          let i4 ← i3 * size
          core_rs.joining.bring j.bytes i4 j.last) else ok j.bytes
      ok (a1, size, j.last))) ⦃ (r : Array U8 262144#usize × Usize × Usize) =>
        Ready parts header.total.val header.index.val d.length r.1 r.2.1 r.2.2 ⦄ := by
    split
    · -- The last part. The others stay where they are.
      rename_i is_last
      have is_last : header.index.val + 1 = header.total.val := by rw [← h1, is_last]
      obtain ⟨ -, fits ⟩ := s.runt is_last
      simp only [WP.spec_ok]
      constructor
      · intro i d' h' lt
        exact h.inner i d' h' (by rw [total_of h']; exact lt)
      · intro i d' h' lt
        obtain rfl : i = header.index.val := by omega
        simp [new] at h'
      · intro lt; omega
      · exact fun _ => len
      · intro some
        obtain ⟨ i, d', lt, h' ⟩ := h.no_inner some
        exact .inr ⟨ i, d', by rw [← total_of h']; exact lt, h' ⟩
      · exact fun _ => .inl is_last
      · intro some; rw [← len]; exact fits some
      · by_cases some : j.size.val = 0
        · rw [some]; omega
        · obtain ⟨ i, d', -, h' ⟩ := h.no_inner some
          rw [← total_of h']; exact h.room
      · exact small
      · exact h.there
    · rename_i not_last
      have not_last : header.index.val + 1 < header.total.val := by
        have : i1.val ≠ header.total.val := fun h => not_last (UScalar.eq_of_val_eq h)
        omega
      obtain ⟨ same, longer, fits ⟩ := s.inner not_last
      have room : header.total.val * size.val ≤ 262144 := by
        rw [← len]
        exact (Nat.mul_le_mul_left _ fits).trans (Nat.mul_div_le _ _)
      split
      · -- This part tells the size. The last part, if it is here, goes to its place.
        rename_i unknown
        have unknown : j.size.val = 0 := by rw [unknown]; rfl
        have only_last {i d'} (h' : parts i = some d') : i + 1 = header.total.val := by
          have := h.within i d' h'
          rw [total_of h'] at this
          by_contra other
          have := h.inner i d' h' (by rw [total_of h']; omega)
          exact h.filled i d' h' (List.length_eq_zero_iff.mp (by omega))
        have two : 1 ≤ header.total.val - 1 := by omega
        have behind : size.val ≤ (header.total.val - 1) * size.val := by
          simpa using Nat.mul_le_mul_right size.val two
        have split_room : (header.total.val - 1) * size.val + size.val = header.total.val * size.val := by
          rw [← Nat.succ_mul]; congr 1; omega
        step as ⟨ i3, h3 ⟩
        step as ⟨ i4, h4 ⟩
        rw [h3] at h4
        step with bring_loop_spec { start := 0#usize, «end» := j.last } j.bytes i4
          (by show j.last.val ≤ i4.val; omega)
          (by show i4.val + j.last.val ≤ 262144; omega) as ⟨ a, h5, h6 ⟩
        constructor
        · intro i d' h' lt
          have := only_last h'; omega
        · intro i d' h' lt
          exact h.runt i d' h' (by rw [total_of h']; exact lt)
        · exact fun _ => len
        · intro lt; omega
        · exact fun _ => .inl not_last
        · intro some
          obtain ⟨ i, d', lt, h' ⟩ := h.no_runt some
          exact .inr ⟨ i, d', only_last h', h' ⟩
        · intro _; show j.last.val ≤ size.val; omega
        · exact room
        · exact h.small
        · intro i d' h' k lt
          have last := only_last h'
          have length := h.runt i d' h' (by rw [total_of h']; exact last)
          have was := h.there i d' h' k lt
          rw [unknown, Nat.mul_zero, Nat.zero_add] at was
          rw [show i = header.total.val - 1 by omega, ← h4, h6 k (Nat.zero_le _) (by show k < j.last.val; omega)]
          exact was
      · rename_i known
        have known : j.size.val ≠ 0 := fun h => known (UScalar.eq_of_val_eq h)
        have size_eq : size = j.size := UScalar.eq_of_val_eq (by rw [← len]; exact same known)
        subst size_eq
        simp only [Std.bind_ok, WP.spec_ok]
        constructor
        · intro i d' h' lt
          exact h.inner i d' h' (by rw [total_of h']; exact lt)
        · intro i d' h' lt
          exact h.runt i d' h' (by rw [total_of h']; exact lt)
        · exact fun _ => len
        · intro lt; omega
        · exact fun _ => .inl not_last
        · intro some
          obtain ⟨ i, d', lt, h' ⟩ := h.no_runt some
          exact .inr ⟨ i, d', by rw [← total_of h']; exact lt, h' ⟩
        · exact h.shorter
        · exact room
        · exact h.small
        · exact h.there
  step with ready as ⟨ a, sz, last, ready ⟩
  have at_most : header.index.val * sz.val + size.val ≤ 262144 := by
    have room := ready.room
    have := Nat.mul_le_mul_right sz.val within
    rw [Nat.succ_mul] at this
    rw [← len]
    rcases Nat.lt_or_ge (header.index.val + 1) header.total.val with lt | ge
    · have := ready.new_inner lt; omega
    · have h1 := ready.new_runt (by omega)
      by_cases zero : sz.val = 0
      · rw [zero]; have := ready.small; omega
      · have := ready.shorter zero; omega
  step as ⟨ place, h2 ⟩
  step with put_loop_spec { start := 0#usize, «end» := size } a place text short
    (by simp [len]) (by simp; omega) as ⟨ a', h3, h4 ⟩
  step as ⟨ seen, h5 ⟩
  refine keeps_put h ready few within s.filled new ?_ ?_ ?_ ?_
  · intro i d' h'; rw [← total_of h']; exact h.within i d' h'
  · rw [h5, Array.set_val_eq]
  · intro k hk
    exact h3 k (by show k < place.val + 0 ∨ place.val + size.val ≤ k; omega)
  · intro k lt
    rw [← h2]
    exact h4 k (Nat.zero_le _) (by show k < size.val; omega)

/-! ## Whether a part belongs to the others -/

theorem same_encoding_spec (a b : Encoding) :
    core_rs.bbqr.Encoding.Insts.CoreCmpPartialEqEncoding.eq a b ⦃ r => r = true ↔ a = b ⦄ := by
  cases a <;> cases b <;>
    simp [core_rs.bbqr.Encoding.Insts.CoreCmpPartialEqEncoding.eq,
      core_rs.bbqr.Encoding.read_discriminant]

theorem e_injective : Function.Injective e := by
  intro a b h; cases a <;> cases b <;> simp_all [e, Meaning.encoding]

theorem same_file_spec (j : Joiner) (header : core_rs.bbqr.Header) :
    Joiner.same_file j header ⦃ r => r = true ↔
      (j.total.val ≠ 0 → j.total.val = header.total.val ∧ e j.encoding = e header.encoding) ⦄ := by
  unfold Joiner.same_file
  split
  · rename_i none
    simp [none]
  · rename_i some
    have some : j.total.val ≠ 0 := fun h => some (UScalar.eq_of_val_eq h)
    split
    · rename_i same
      apply WP.spec_mono (same_encoding_spec j.encoding header.encoding)
      intro r hr
      rw [hr, ← same]
      exact ⟨ fun h _ => ⟨ rfl, by rw [h] ⟩, fun h => e_injective (h some).2 ⟩
    · rename_i other
      simp only [WP.spec_ok]
      exact ⟨ fun h => by simp at h, fun h => absurd (UScalar.eq_of_val_eq (h some).1) other ⟩

theorem right_size_spec (j : Joiner) (header : core_rs.bbqr.Header) (size : Usize)
    (within : header.index.val < header.total.val) :
    Joiner.right_size j header size ⦃ r => r = true ↔
      (header.index.val + 1 < header.total.val →
        (j.size.val ≠ 0 → size.val = j.size.val) ∧ j.last.val ≤ size.val) ∧
      (header.index.val + 1 = header.total.val →
        (j.last.val ≠ 0 → size.val = j.last.val) ∧ (j.size.val ≠ 0 → size.val ≤ j.size.val)) ⦄ := by
  have zero : (0#usize : Usize).val = 0 := rfl
  have same (a b : Usize) : a = b ↔ a.val = b.val := ⟨ congrArg _, UScalar.eq_of_val_eq ⟩
  unfold Joiner.right_size
  step as ⟨ i, hi ⟩
  split_ifs <;> simp only [WP.spec_ok, decide_eq_true_eq, true_iff, Bool.false_eq_true, false_iff] <;>
    simp only [same, UScalar.le_equiv, ge_iff_le, zero] at * <;> omega

theorem fits_spec (header : core_rs.bbqr.Header) (size : Usize)
    (within : header.index.val < header.total.val) :
    core_rs.joining.fits header size ⦃ r => r = true ↔
      (header.index.val + 1 < header.total.val → size.val ≤ 262144 / header.total.val) ⦄ := by
  have most : core_rs.joining.MAX_JOINED.val = 262144 := by simp [core_rs.joining.MAX_JOINED]
  unfold core_rs.joining.fits
  step as ⟨ i, hi ⟩
  split
  · rename_i last
    simp only [WP.spec_ok, true_iff]
    intro lt; rw [last] at hi; omega
  · rename_i other
    have other : i.val ≠ header.total.val := fun h => other (UScalar.eq_of_val_eq h)
    step as ⟨ n, hn ⟩
    rw [most] at hn
    simp only [decide_eq_true_eq, UScalar.le_equiv, hn]
    exact ⟨ fun h _ => h, fun h => h (by omega) ⟩

/-! ## One more part -/

theorem part_text (encoding : Spec.Encoding) (total i : Nat) (d : List UInt8) :
    Spec.bbqrPart encoding Spec.psbtType total i d = headerText encoding total i ++ encoding.write d := rfl

theorem header_length (encoding : Spec.Encoding) (total i : Nat) :
    (headerText encoding total i).length = 8 := by cases encoding <;> rfl

theorem header_injective {en en' : Spec.Encoding} {total total' i i' : Nat} (h1 : total ≤ 1295)
    (h2 : total' ≤ 1295) (h3 : i < total) (h4 : i' < total')
    (h : headerText en total i = headerText en' total' i') : en = en' ∧ total = total' ∧ i = i' := by
  obtain ⟨ a, b, c, d, x, e1, e2, e3, e4 ⟩ := header_text en total i
  obtain ⟨ a', b', c', d', x', e1', e2', e3', e4' ⟩ := header_text en' total' i'
  rw [e4, e4'] at h
  simp only [List.cons.injEq, and_true, true_and] at h
  obtain ⟨ rfl, rfl, rfl, rfl, rfl ⟩ := h
  refine ⟨ ?_, base36_injective h1 h2 (e1.trans e1'.symm),
    base36_injective (by omega) (by omega) (e2.trans e2'.symm) ⟩
  have := e3.trans e3'.symm
  cases en <;> cases en' <;> first | rfl | (simp [Spec.Encoding.letter, Spec.ascii] at this)

theorem write_injective (en : Spec.Encoding) {d d' : List UInt8} (h : en.write d = en.write d') :
    d = d' := by
  have values_same : values en d = values en d' := by
    rw [write_eq, write_eq] at h
    have len : (values en d).length = (values en d').length := by simpa using congrArg List.length h
    refine same_values len fun k lt => ?_
    have lt' : k < (values en d').length := by rw [← len]; exact lt
    have at_ : _ = _ := congrArg (·[k]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt',
      Option.map_some, Option.some.injEq] at at_
    have l1 := values_lt en d k
    have l2 := values_lt en d' k
    rw [List.getD_eq_getElem _ _ lt] at l1 ⊢
    rw [List.getD_eq_getElem _ _ lt'] at l2 ⊢
    exact alphabet_injective en l1 l2 at_
  have len : d.length = d'.length := by
    have := congrArg List.length values_same
    rw [values_length, values_length] at this
    cases en <;> simp only [width] at this <;> omega
  apply List.ext_getElem len
  intro i h1 h2
  have := read_back en d i
  rw [values_same, read_back] at this
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact UInt8.toNat_inj.mp this.symm

theorem add_spec {j : Joiner} {parts : Parts} (h : Keeps j parts) (text : Slice U8) :
    Joiner.add j text ⦃ (r : core.result.Result Unit core_rs.refusal.Refusal × Joiner) =>
      match r.1 with
      | .Ok _ => ∃ i d, Suits j parts (e r.2.encoding) r.2.total.val i d ∧
          (parts i = none ∨ parts i = some d) ∧
          Meaning.bytes text.val = Spec.bbqrPart (e r.2.encoding) Spec.psbtType r.2.total.val i d ∧
          Keeps r.2 (Function.update parts i (some d))
      | .Err _ => r.2 = j ∧ ∀ encoding total i d, Suits j parts encoding total i d →
          (parts i = none ∨ parts i = some d) → text.val.length ≤ 4296 →
          Meaning.bytes text.val ≠ Spec.bbqrPart encoding Spec.psbtType total i d ⦄ := by
  have eight : core_rs.bbqr.HEADER.val = 8 := by simp [core_rs.bbqr.HEADER]
  -- A text is one part in one way only.
  have apart {en en' : Spec.Encoding} {total total' i i' : Nat} {d d' : List UInt8}
      (h : Spec.bbqrPart en Spec.psbtType total i d = Spec.bbqrPart en' Spec.psbtType total' i' d') :
      headerText en total i = headerText en' total' i' ∧ en.write d = en'.write d' :=
    List.append_inj h (by rw [header_length, header_length])
  have parts_of {l : List UInt8} {en : Spec.Encoding} {total i : Nat} {d : List UInt8}
      (h : l = Spec.bbqrPart en Spec.psbtType total i d) :
      l.take 8 = headerText en total i ∧ l.drop 8 = en.write d := by
    subst h
    exact ⟨ List.take_left' (header_length ..), List.drop_left' (header_length ..) ⟩
  unfold Joiner.add
  step with read_header_spec text as ⟨ r, h1 ⟩
  rcases r with header | refusal
  swap
  · question_mark
    exact ⟨ trivial, fun en total i d s _ _ text_is => h1 en total i s.few s.within (parts_of text_is).1 ⟩
  obtain ⟨ long, few, within, head ⟩ := h1
  question_mark
  step as ⟨ data, h2 ⟩
  have h2 : Meaning.bytes data.val = (Meaning.bytes text.val).drop 8 := by
    rw [h2, eight]; simp [Meaning.bytes, List.map_drop]
  have data_short : text.val.length ≤ 4296 → data.val.length ≤ 4296 := by
    intro short
    have := congrArg List.length h2
    simp only [bytes_length, List.length_drop] at this
    omega
  step with data_size_spec header.encoding data as ⟨ r, h3 ⟩
  rcases r with size | refusal
  swap
  · question_mark
    refine ⟨ trivial, fun en total i d s _ short text_is => ?_ ⟩
    obtain ⟨ h4, h5 ⟩ := parts_of text_is
    obtain ⟨ rfl, -, - ⟩ := header_injective s.few few s.within within (h4.symm.trans head)
    exact h3 d s.filled (data_short short) (h2.trans h5)
  obtain ⟨ d, filled, len, small, short, data_is ⟩ := h3
  question_mark
  -- The text is this one part.
  have text_is : Meaning.bytes text.val =
      Spec.bbqrPart (e header.encoding) Spec.psbtType header.total.val header.index.val d := by
    rw [part_text, ← head, ← data_is, h2, List.take_append_drop]
  have this_one {en : Spec.Encoding} {total i : Nat} {d' : List UInt8} (s : Suits j parts en total i d')
      (h : Meaning.bytes text.val = Spec.bbqrPart en Spec.psbtType total i d') :
      Suits j parts (e header.encoding) header.total.val header.index.val d ∧
        i = header.index.val ∧ d' = d := by
    obtain ⟨ h4, h5 ⟩ := apart (h.symm.trans text_is)
    obtain ⟨ rfl, rfl, rfl ⟩ := header_injective s.few few s.within within h4
    obtain rfl := write_injective _ h5
    exact ⟨ s, rfl, rfl ⟩
  step with same_file_spec j header as ⟨ b, h4 ⟩
  split
  swap
  · rename_i no
    simp only [WP.spec_ok]
    refine ⟨ trivial, fun en total i d' s _ _ text_is => no (h4.mpr (this_one s text_is).1.same_file) ⟩
  rename_i yes
  have same_file := h4.mp yes
  step with right_size_spec j header size within as ⟨ b1, h5 ⟩
  split
  swap
  · rename_i no
    simp only [WP.spec_ok]
    refine ⟨ trivial, fun en total i d' s _ _ text_is => no (h5.mpr ?_) ⟩
    have s := (this_one s text_is).1
    rw [← len]
    exact ⟨ fun lt => ⟨ (s.inner lt).1, (s.inner lt).2.1 ⟩, s.runt ⟩
  rename_i yes
  have right_size := h5.mp yes
  step with fits_spec header size within as ⟨ b2, h6 ⟩
  split
  swap
  · rename_i no
    simp only [WP.spec_ok]
    refine ⟨ trivial, fun en total i d' s _ _ text_is => no (h6.mpr ?_) ⟩
    have s := (this_one s text_is).1
    rw [← len]
    exact fun lt => (s.inner lt).2.2
  rename_i yes
  have fits := h6.mp yes
  have suits : Suits j parts (e header.encoding) header.total.val header.index.val d := by
    rw [← len] at right_size fits
    exact ⟨ few, within, filled, same_file, fun lt => ⟨ (right_size.1 lt).1, (right_size.1 lt).2, fits lt ⟩,
      right_size.2 ⟩
  have seen_len : j.seen.val.length = 1295 := by simp
  step as ⟨ b3, h7 ⟩
  have h7 : b3 = (parts header.index.val).isSome := by
    rw [← h.flags _ (by omega), getElem!_pos j.seen.val _ (by omega)]; exact h7
  split
  swap
  · rename_i no
    have new : parts header.index.val = none := by simpa [h7] using no
    step with take_spec h suits new data_is short len small as ⟨ j', keeps, total_eq, encoding_eq ⟩
    exact ⟨ header.index.val, d, by rw [total_eq, encoding_eq]; exact suits, .inl new,
      by rw [total_eq, encoding_eq]; exact text_is, keeps ⟩
  rename_i yes
  obtain ⟨ d', here ⟩ : ∃ d', parts header.index.val = some d' := Option.isSome_iff_exists.mp (h7 ▸ yes)
  have within' := h.within _ _ here
  have total_eq : j.total.val = header.total.val := (same_file (by omega)).1
  have encoding_eq : e j.encoding = e header.encoding := (same_file (by omega)).2
  have len' : d'.length = size.val := by
    have pos := List.length_pos_iff.mpr (h.filled _ _ here)
    rcases Nat.lt_or_ge (header.index.val + 1) header.total.val with lt | ge
    · have h1 := h.inner _ _ here (by omega)
      rw [h1]; exact ((right_size.1 lt).1 (by omega)).symm
    · have h1 := h.runt _ _ here (by omega)
      rw [h1]; exact ((right_size.2 (by omega)).1 (by omega)).symm
  have room : header.index.val * j.size.val + size.val ≤ 262144 := by
    have room := h.room
    have := Nat.mul_le_mul_right j.size.val within
    rw [Nat.succ_mul, ← total_eq] at this
    by_cases zero : j.size.val = 0
    · rw [zero]; omega
    · have : size.val ≤ j.size.val := by
        rcases Nat.lt_or_ge (header.index.val + 1) header.total.val with lt | ge
        · exact le_of_eq ((right_size.1 lt).1 zero)
        · exact (right_size.2 (by omega)).2 zero
      omega
  step as ⟨ place, h8 ⟩
  step with is_there_loop_spec { start := 0#usize, «end» := size } j.bytes place true data_is short
    (by simp [len]) (by simp; omega) as ⟨ b4, h9 ⟩
  -- The bytes in the memory are those of the old part.
  have there := h.there _ _ here
  have same_iff : b4 = true ↔ d' = d := by
    rw [h9]
    constructor
    · intro same
      apply List.ext_getElem (by omega)
      intro k h1 h2
      have := same k (Nat.zero_le _) (by show k < size.val; omega)
      rw [h8, there k h1, getElem!_pos d' k h1, getElem!_pos d k h2] at this
      exact this
    · rintro rfl
      exact fun k _ lt => by rw [h8]; exact there k (by rw [len]; exact lt)
  split
  · rename_i yes
    obtain rfl := same_iff.mp yes
    simp only [WP.spec_ok]
    refine ⟨ header.index.val, d', by rw [total_eq, encoding_eq]; exact suits, .inr here,
      by rw [total_eq, encoding_eq]; exact text_is, ?_ ⟩
    rw [← here, Function.update_eq_self]
    exact h
  · rename_i no
    simp only [WP.spec_ok]
    refine ⟨ trivial, fun en total i d'' s old _ text_is => no (same_iff.mpr ?_) ⟩
    obtain ⟨ -, rfl, rfl ⟩ := this_one s text_is
    simpa [here] using old

/-! ## The whole file -/

theorem missing_spec {j : Joiner} {parts : Parts} (h : Keeps j parts) :
    Joiner.missing j ⦃ r => r.val = 0 ↔ ∀ i < j.total.val, (parts i).isSome ⦄ := by
  unfold Joiner.missing
  have few := h.few
  apply WP.spec_mono (missing_loop_spec { start := 0#usize, «end» := j.total } j.seen 0#usize
    (by simpa using few) (by simp))
  intro r hr
  rw [hr]
  constructor
  · rintro ⟨ -, all ⟩ i lt
    rw [← h.flags i (by omega)]; exact all i (Nat.zero_le _) lt
  · exact fun all => ⟨ rfl, fun i _ lt => by
      have lt : i < j.total.val := lt
      rw [h.flags i (by omega)]; exact all i lt ⟩

/-- All parts one after the other, if each of them is here. -/
def blocksOf (total : Nat) (parts : Parts) : List (List UInt8) :=
  (List.range total).map fun i => (parts i).getD []

theorem blocksOf_get {total : Nat} {parts : Parts} (all : ∀ i < total, (parts i).isSome) {i : Nat}
    {d : List UInt8} : (blocksOf total parts)[i]? = some d ↔ i < total ∧ parts i = some d := by
  simp only [blocksOf, List.getElem?_map]
  by_cases lt : i < total
  · rw [List.getElem?_range lt]
    have := all i lt
    cases e : parts i <;> simp_all
  · rw [List.getElem?_eq_none (by simpa using lt)]; simp [lt]

theorem blocks_are {j : Joiner} {parts : Parts} (h : Keeps j parts) (some : j.total.val ≠ 0)
    (all : ∀ i < j.total.val, (parts i).isSome) : Spec.Blocks (blocksOf j.total.val parts) := by
  have len : (blocksOf j.total.val parts).length = j.total.val := by simp [blocksOf]
  constructor
  · intro none; rw [none] at len; exact some len.symm
  · rw [len]; exact h.few
  · intro b mem
    obtain ⟨ i, hi ⟩ := List.mem_iff_getElem?.mp mem
    exact h.filled i b ((blocksOf_get all).mp hi).2
  · intro i i' a b ha hb lt lt'
    rw [len] at lt lt'
    rw [h.inner i a ((blocksOf_get all).mp ha).2 lt, h.inner i' b ((blocksOf_get all).mp hb).2 lt']
  · intro i i' a b ha hb lt last
    rw [len] at lt last
    have ha := ((blocksOf_get all).mp ha).2
    rw [h.inner i a ha lt, h.runt i' b ((blocksOf_get all).mp hb).2 last]
    refine h.shorter ?_
    have := List.length_pos_iff.mpr (h.filled i a ha)
    rw [h.inner i a ha lt] at this
    omega

/-- The start of the memory is the parts, one after the other. -/
theorem joined_bytes {j : Joiner} {parts : Parts} (h : Keeps j parts) (some : j.total.val ≠ 0)
    (all : ∀ i < j.total.val, (parts i).isSome) :
    (Meaning.bytes j.bytes.val).take ((j.total.val - 1) * j.size.val + j.last.val) =
      (blocksOf j.total.val parts).flatten := by
  have memory : (Meaning.bytes j.bytes.val).length = 262144 := by rw [bytes_length]; simp
  have piece {i : Nat} {d : List UInt8} (here : parts i = Option.some d) (n : Nat) (len : d.length = n)
      (room : i * j.size.val + n ≤ 262144) :
      ((Meaning.bytes j.bytes.val).drop (i * j.size.val)).take n = d := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_drop, memory]; omega
    · intro k h1 h2
      have := h.there i d here k h2
      rw [getElem!_pos j.bytes.val _ (by simp; omega), getElem!_pos d k h2] at this
      simp only [List.getElem_take, List.getElem_drop, Meaning.bytes, List.getElem_map]
      exact this
  have room := h.room
  have inner (n : Nat) (le : n ≤ j.total.val - 1) :
      (Meaning.bytes j.bytes.val).take (n * j.size.val) =
        ((List.range n).map fun i => (parts i).getD []).flatten := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨ d, here ⟩ := Option.isSome_iff_exists.mp (all n (by omega))
      have := Nat.mul_le_mul_right j.size.val (show n + 1 ≤ j.total.val by omega)
      rw [List.range_succ, List.map_append, List.flatten_append, ← ih (by omega), Nat.succ_mul,
        List.take_add, piece here _ (h.inner n d here (by omega)) (by rw [Nat.succ_mul] at this; omega)]
      simp [here]
  obtain ⟨ n, e ⟩ : ∃ n, j.total.val = n + 1 := ⟨ j.total.val - 1, by omega ⟩
  have inner := inner n (by omega)
  obtain ⟨ d, here ⟩ := Option.isSome_iff_exists.mp (all n (by omega))
  have fits : n * j.size.val + j.last.val ≤ 262144 := by
    by_cases zero : j.size.val = 0
    · rw [zero]; have := h.small; omega
    · have := h.shorter zero
      rw [e, Nat.succ_mul] at room; omega
  rw [blocksOf, e, Nat.add_sub_cancel, List.take_add, inner, List.range_succ, List.map_append,
    List.flatten_append, piece here _ (h.runt n d here (by omega)) fits]
  simp [here]

theorem joined_spec {j : Joiner} {parts : Parts} (h : Keeps j parts) :
    Joiner.joined j ⦃ r =>
      match r with
      | some file => j.total.val ≠ 0 ∧ (∀ i < j.total.val, (parts i).isSome) ∧
          Meaning.bytes file.val = (blocksOf j.total.val parts).flatten
      | none => j.total.val = 0 ∨ ∃ i < j.total.val, parts i = none ⦄ := by
  unfold Joiner.joined
  split
  · rename_i empty
    simp only [WP.spec_ok]
    exact .inl (by rw [empty]; rfl)
  rename_i some
  have some : j.total.val ≠ 0 := fun h => some (UScalar.eq_of_val_eq h)
  step with missing_spec h as ⟨ n, hn ⟩
  split
  · rename_i left
    have left : n.val ≠ 0 := fun h => bne_iff_ne.mp left (UScalar.eq_of_val_eq h)
    simp only [WP.spec_ok]
    refine .inr ?_
    by_contra all
    simp only [not_exists, not_and] at all
    exact left (hn.mpr fun i lt => Option.isSome_iff_ne_none.mpr (all i lt))
  rename_i none_left
  have all := hn.mp (by rw [not_not.mp fun h => none_left (bne_iff_ne.mpr h)]; rfl)
  have room := h.room
  obtain ⟨ m, e ⟩ : ∃ m, j.total.val = m + 1 := ⟨ j.total.val - 1, by omega ⟩
  have fits : (j.total.val - 1) * j.size.val + j.last.val ≤ 262144 := by
    by_cases zero : j.size.val = 0
    · rw [zero]; have := h.small; omega
    · have := h.shorter zero
      rw [e, Nat.succ_mul] at room; rw [e, Nat.add_sub_cancel]; omega
  step as ⟨ i1, h1 ⟩
  rw [← h1] at fits
  step as ⟨ i2, h2 ⟩
  step as ⟨ i3, h3 ⟩
  step as ⟨ s, h4, _ ⟩
  refine ⟨ some, all, ?_ ⟩
  rw [← joined_bytes h some all, h4, ← h1, ← h2, ← h3]
  simp [Meaning.bytes, List.slice, Array.to_slice, List.map_take]

theorem none_seen (n : Usize) (i : Nat) (lt : i < n.val) : (Array.repeat n false).val[i]! = false := by
  rw [getElem!_pos (Array.repeat n false).val i (by simpa using lt)]
  simp [Array.repeat_val]

theorem new_joiner_spec : Joiner.new ⦃ j => Keeps j fun _ => none ⦄ := by
  unfold Joiner.new
  simp only [WP.spec_ok]
  exact empty_keeps rfl rfl rfl fun i lt => none_seen 1295#usize i lt

theorem clear_spec (j : Joiner) : Joiner.clear j ⦃ j' => Keeps j' fun _ => none ⦄ := by
  unfold Joiner.clear
  simp only [WP.spec_ok]
  exact empty_keeps rfl rfl rfl fun i lt => none_seen 1295#usize i lt

end Proofs.Codes
