import OxivaultSigner.Proofs.Shared

/-! # BIP-380 checksum of the complete descriptor body -/

open Aeneas Aeneas.Std Result core_rs
open Spec.Shared Meaning

namespace Proofs.Shared

private theorem position_loop (a : Slice U8) (b : U8) (i : Usize) :
    descriptor.position_loop a b i ⦃ r =>
      r.map UScalar.val = ((bytes (a.val.drop i.val)).idxOf? (byte b)).map (i.val + ·) ⦄ := by
  unfold descriptor.position_loop
  dsimp only
  split
  · rename_i more
    have lt : i.val < a.val.length := more
    step as ⟨ x, hx ⟩
    rw [List.drop_eq_getElem_cons lt, ← hx, bytes, List.map_cons, List.idxOf?_cons]
    simp only [beq_iff_eq, byte_injective.eq_iff]
    split
    · simp
    · step as ⟨ j, hj ⟩
      apply WP.spec_mono (position_loop a b j)
      intro r hr
      simp only [hr, hj, bytes, Option.map_map, Function.comp_def]
      congr 1
      funext
      omega
  · rename_i done
    have le : a.val.length ≤ i.val := Nat.le_of_not_gt done
    simp [List.drop_eq_nil_of_le le, bytes]
termination_by a.val.length - i.val
decreasing_by simp_all; omega

@[step]
theorem position_spec (a : Slice U8) (b : U8) :
    descriptor.position a b ⦃ r => r.map UScalar.val = (bytes a.val).idxOf? (byte b) ⦄ := by
  simpa [descriptor.position] using position_loop a b 0#usize

private theorem mask (x m : U64) (n : Nat) (e : m.val = 2 ^ n) :
    ((x &&& m) != 0#u64) = true ↔ x.val.testBit n = true := by
  have h : (x &&& m).val = 0 ↔ x.val.testBit n = false := by
    rw [UScalar.val_and, e, Nat.and_two_pow]
    cases x.val.testBit n <;> simp
  rw [← Bool.not_eq_false (x.val.testBit n), ← h]
  simp

private theorem choose (p : Prop) [Decidable p] (x y : U64) :
    (if p then (ok x : Result U64) else ok y) = ok (if p then x else y) := by split <;> rfl

private theorem val_if (p : Prop) [Decidable p] (x y : U64) :
    (if p then x else y).val = if p then x.val else y.val := by split <;> rfl

@[step]
theorem polymod_spec (s v : U64) :
    descriptor.step s v ⦃ r => r.val = polymod s.val v.val ⦄ := by
  unfold descriptor.step
  step as ⟨ top, ht, _ ⟩
  step as ⟨ modulus, hm, _ ⟩
  step as ⟨ lo, hl ⟩
  step as ⟨ shifted, hs, _ ⟩
  have hm' : modulus.val = 2 ^ 35 := hm.trans (by simp only [U64.size, U64.numBits, UScalarTy.numBits]; decide)
  have shift : shifted.val = ((s.val % (2 ^ 35)) <<< 5) := by
    rw [hs, hl, hm', Nat.mod_eq_of_lt]
    simp only [Nat.shiftLeft_eq, U64.size, U64.numBits, UScalarTy.numBits]
    omega
  simp only [lift, Std.bind_ok, choose, WP.spec_ok, val_if, UScalar.val_xor, shift,
    mask top 1#u64 0 rfl, mask top 2#u64 1 rfl, mask top 4#u64 2 rfl,
    mask top 8#u64 3 rfl, mask top 16#u64 4 rfl, ht]
  rfl

private theorem input_eq : bytes descriptor.CHECKSUM_INPUT.val = inputAlphabet := by
  simp only [descriptor.CHECKSUM_INPUT, Array.make, bytes]
  rfl

private theorem output_eq : bytes descriptor.CHECKSUM_OUTPUT.val = checksumAlphabet := by
  simp only [descriptor.CHECKSUM_OUTPUT, Array.make, bytes]
  rfl

private def symbols (count groups : Nat) : List Nat → List Nat
  | [] => if count = 0 then [] else [groups]
  | x :: xs =>
    let g := 3 * groups + x / 32
    x % 32 :: (if count = 2 then g :: symbols 0 0 xs else symbols (count+1) g xs)

private theorem triples (xs : List Nat) : symbols 0 0 xs = checksumSymbols xs := by
  match xs with
  | [] | [_] | [_, _] => simp [symbols, checksumSymbols, Nat.mul_comm]
  | a :: b :: c :: rest =>
    simp [symbols, checksumSymbols, triples rest, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm]

private def bodySum (s g n : Nat) (xs : List UInt8) : Option Nat := do
  let ps ← xs.mapM (fun b => inputAlphabet.idxOf? b)
  return (symbols n g ps).foldl polymod s

private theorem sum_cons (s g n : Nat) (x : UInt8) (xs : List UInt8) :
    bodySum s g n (x :: xs) = (do
      let p ← inputAlphabet.idxOf? x
      let v := polymod s (p % 32)
      let h := 3 * g + p / 32
      if n = 2 then bodySum (polymod v h) 0 0 xs else bodySum v h (n+1) xs) := by
  unfold bodySum
  rw [List.mapM_cons]
  cases inputAlphabet.idxOf? x <;> cases xs.mapM (fun b => inputAlphabet.idxOf? b) <;>
    by_cases e : n = 2 <;> simp [symbols, e]

private theorem body_loop (it : core.slice.iter.Iter U8) (s g : U64) (n : I32)
    (count : 0 ≤ n.val ∧ n.val ≤ 2) (small : g.val ≤ 4 * n.val.toNat ∧ (n.val = 1 → g.val ≤ 2)) :
    descriptor.checksum_body_loop it s g n ⦃ r => r.map UScalar.val =
      bodySum s.val g.val n.val.toNat (bytes (it.slice.val.drop it.i)) ⦄ := by
  unfold descriptor.checksum_body_loop
  step as ⟨ o, next, h ⟩
  rcases h with ⟨ more, rfl, h1, h2 ⟩ | ⟨ done, rfl ⟩
  · rw [List.drop_eq_getElem_cons more, bytes, List.map_cons, sum_cons]
    simp only [lift, Std.bind_ok]
    step as ⟨ pos, hp ⟩
    rw [Array.val_to_slice, input_eq] at hp
    rw [← hp]
    cases pos with
    | none => simp
    | some p =>
      have lt : p.val < 95 := by
        have h := (List.idxOf?_eq_some_iff.mp hp.symm).choose
        rw [← input_eq, bytes_length] at h
        simpa using h
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      have cast : (UScalar.cast .U64 p).val = p.val := by scalar_tac
      step as ⟨ lo, hlo ⟩
      step as ⟨ v, hv ⟩
      have bound : g.val ≤ 8 := by omega
      step as ⟨ a, ha ⟩
      step as ⟨ hi, hhi ⟩
      step as ⟨ b, hb ⟩
      step as ⟨ m, hm ⟩
      rw [hlo, cast] at hv
      rw [ha, hhi, cast, Nat.mul_comm] at hb
      split
      · rename_i three
        have eq : n.val.toNat = 2 := by scalar_tac
        step as ⟨ u, hu ⟩
        apply WP.spec_mono (body_loop next u 0#u64 0#i32 (by simp) (by simp))
        intro r hr
        simpa [eq, hu, hv, hb, h1, h2, bytes] using hr
      · rename_i notThree
        have ne : n.val.toNat ≠ 2 := by scalar_tac
        have inc : m.val.toNat = n.val.toNat + 1 := by omega
        apply WP.spec_mono (body_loop next v b m (by omega) (by constructor <;> omega))
        intro r hr
        simpa [ne, hv, hb, inc, h1, h2, bytes] using hr
  · simp only [List.drop_eq_nil_of_le done]
    split
    · rename_i pos
      step as ⟨ v, hv ⟩
      have ne : n.val.toNat ≠ 0 := by scalar_tac
      simp [bodySum, bytes, symbols, ne, hv]
    · rename_i zero
      have eq : n.val.toNat = 0 := by scalar_tac
      simp [bodySum, bytes, symbols, eq]
termination_by it.slice.val.length - it.i
decreasing_by all_goals rw [h1, h2]; omega

private theorem next_i32 (it : core.ops.range.Range I32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 it ⦃ o next =>
      (it.start.val < it.end.val ∧ o = some it.start ∧
        next.start.val = it.start.val + 1 ∧ next.end = it.end) ∨
      (it.end.val ≤ it.start.val ∧ o = none) ⦄ := by
  have lt : ∀ a b : I32, core.cmp.PartialOrdI32.lt a b = ok (decide (a.val < b.val)) :=
    fun _ _ => rfl
  have clone : ∀ a : I32, core.clone.CloneI32.clone a = ok a := fun _ => rfl
  simp only [core.iter.range.IteratorRange.next, core.iter.range.StepI32,
    core.iter.range.IScalarStep, lt, clone, Std.bind_ok, decide_eq_true_eq]
  split
  · rename_i more
    have good : it.start.val < I32.max := by scalar_tac
    simp [core.iter.range.IScalarStep.forward_checked, good, more]
  · simp; omega

private theorem zeros (it : core.ops.range.Range I32) (s : U64)
    (last : it.end.val = 8) (le : it.start.val ≤ 8) :
    descriptor.checksum_loop it s ⦃ r => r.val =
      (List.replicate (8 - it.start.val).toNat 0).foldl polymod s.val ⦄ := by
  unfold descriptor.checksum_loop
  step with next_i32 it as ⟨ o, next, hi ⟩
  rcases hi with ⟨ more, rfl, hs, he ⟩ | ⟨ done, rfl ⟩
  · simp only
    step as ⟨ v, hv ⟩
    have e : (8 - it.start.val).toNat = (8 - next.start.val).toNat + 1 := by omega
    rw [e, List.replicate_succ, List.foldl_cons, ← hv]
    exact zeros next v (by rw [he, last]) (by omega)
  · have e : it.start.val = 8 := by omega
    simp [e]
termination_by (8 - it.start.val).toNat
decreasing_by omega

private def digit (s i : Nat) : Option UInt8 :=
  checksumAlphabet[(s >>> (5 * (7 - i))) % 32]?

private theorem text_loop (it : core.ops.range.Range Usize) (s : U64)
    (out : Array U8 8#usize) (original : Nat)
    (last : it.end.val = 8) (le : it.start.val ≤ 8)
    (shift : s.val = original >>> (5 * it.start.val))
    (suffix : ∀ i, 8 - it.start.val ≤ i → i < 8 →
      (bytes out.val)[i]? = digit original i) :
    descriptor.checksum_text_loop it s out ⦃ r =>
      ∀ i, i < 8 → (bytes r.val)[i]? = digit original i ⦄ := by
  unfold descriptor.checksum_text_loop
  step as ⟨ o, next, hi ⟩
  rcases hi with ⟨ more, rfl, hs, he ⟩ | ⟨ done, rfl ⟩
  · simp only
    step as ⟨ d, hd ⟩
    have limit : d.val < 32 := by omega
    have cast : (UScalar.cast .Usize d).val = d.val := by
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      cases System.Platform.numBits_eq <;> simp [*] <;> omega
    simp only [lift, Std.bind_ok]
    step as ⟨ ch, hc ⟩
    step as ⟨ j, hj ⟩
    step as ⟨ out', ho ⟩
    step as ⟨ v, hv, _ ⟩
    refine text_loop next v out' original (by rw [he, last]) (by omega) ?_ ?_
    · rw [hv, shift, ← Nat.shiftRight_add, hs, Nat.mul_add, Nat.mul_one]
    intro i lo hi
    rw [ho, Array.set_val_eq, bytes, List.getElem?_map, List.getElem?_set]
    split
    · rename_i eq
      have e : i = j.val := by omega
      have atDigit : 7 - i = it.start.val := by omega
      rw [digit, atDigit, ← shift, ← hd, ← cast, ← output_eq, bytes, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [cast]; simpa using limit)]
      simp [hc]; omega
    · simpa only [bytes, List.getElem?_map] using suffix i (by omega) hi
  · simp only [WP.spec_ok]
    exact fun i h => suffix i (by omega) h
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega

private theorem map_range {α : Type} (f : Nat → Option α) (l : List α) (n : Nat)
    (size : l.length = n) (atIndex : ∀ i, i < n → l[i]? = f i) :
    (List.range n).mapM f = some l := by
  induction n generalizing l with
  | zero => simp_all
  | succ n ih =>
    have h : n < l.length := by omega
    have earlier := ih (l.take n) (by simp [size]) (fun i lt => by
      simpa [List.getElem?_take, lt] using atIndex i (by omega))
    rw [List.range_succ, List.mapM_append, earlier, List.mapM_cons,
      ← atIndex n (by omega), List.getElem?_eq_getElem h]
    have e : l.take (n+1) = l := by rw [← size, List.take_length]
    rw [List.take_add_one, List.getElem?_eq_getElem h] at e
    change some (l.take n ++ [l[n]]) = some l
    exact congrArg some e

private theorem text_spec (s : U64) :
    descriptor.checksum_text s ⦃ out =>
      (List.range 8).mapM (digit s.val) = some (bytes out.val) ⦄ := by
  unfold descriptor.checksum_text
  apply WP.spec_mono (text_loop ⟨0#usize, 8#usize⟩ s _ s.val rfl (by simp)
    (by simp) (by simp; intros; omega))
  intro out h
  exact map_range _ _ _ (by simp [bytes]) h

/-- The eight output characters, or rejection of an input outside the BIP-380 alphabet. -/
@[step]
theorem checksum_spec (body : Slice U8) :
    descriptor.checksum body ⦃ r =>
      r.map (fun a => bytes a.val) = Spec.Shared.checksum (bytes body.val) ⦄ := by
  unfold descriptor.checksum descriptor.checksum_body
  step as ⟨ it, h1, h2 ⟩
  step with body_loop it 1#u64 0#u64 0#i32 (by simp) (by simp) as ⟨ result, hr ⟩
  simp only [bodySum, h1, h2, List.drop_zero, Option.bind_eq_bind] at hr
  unfold Spec.Shared.checksum
  cases ps : (bytes body.val).mapM (fun b => inputAlphabet.idxOf? b) with
  | none =>
    rw [ps] at hr
    cases result <;> simp [Option.bind_eq_bind] at hr ⊢
  | some positions =>
    cases result with
    | none => simp [ps] at hr
    | some s =>
      simp [ps, triples] at hr
      simp only [Option.bind_eq_bind, Option.bind_some]
      step with zeros ⟨0#i32, 8#i32⟩ s rfl (by simp) as ⟨ u, hu ⟩
      simp only [lift, Std.bind_ok]
      step with text_spec (u ^^^ 1#u64) as ⟨ out, ho ⟩
      rw [List.foldl_append, ← hr]
      change u.val = (List.replicate 8 0).foldl polymod s.val at hu
      rw [← hu]
      rw [UScalar.val_xor] at ho
      exact ho.symm

end Proofs.Shared
