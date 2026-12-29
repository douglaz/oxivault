
import OxivaultSigner.Proofs.DescriptorList

/-! # Decomposing the checksummed descriptor grammar -/

open Aeneas Aeneas.Std Result core_rs
open Meaning Meaning.Shared Spec.Shared

namespace Proofs.Shared

abbrev opening := ascii "wsh(sortedmulti("

private theorem commas (tokens : List (List UInt8)) (ss : List Signer)
    (parsed : tokens.mapM parseSigner = some ss)
    (part : List UInt8) (clean : 44 ∉ part) :
    (part ++ joined tokens).splitOn 44 = part :: tokens := by
  induction tokens generalizing ss part with
  | nil => simpa [joined] using List.splitOn_eq_singleton clean
  | cons token tokens ih =>
    rw [List.mapM_cons] at parsed
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨s, h, extra, hs, _⟩ := parsed
    change (part ++ 44 :: (token ++ joined tokens)).splitOn 44 = _
    rw [split_separator _ _ clean, ih extra hs token (entry_clean (parsed_entry h))]

theorem opening_size : opening.length = 16 := rfl

def Form (text : List UInt8) (w : Wallet) : Prop :=
  let body := text.take (text.length - 9)
  9 ≤ text.length ∧
  (∃ check, checksum body = some check ∧ text.drop body.length = 35 :: check) ∧
  ∃ digits tokens, body = opening ++ (digits ++ joined tokens) ++ [41,41] ∧
    decimal digits = some w.required ∧ tokens.mapM parseSigner = some w.signers ∧
    2 ≤ w.required ∧ w.required ≤ w.signers.length ∧ w.signers.length ≤ 5 ∧
    (points w.signers).Nodup

theorem read_of_form (text : List UInt8) (w : Wallet) (h : Form text w) :
    read text = some w := by
  obtain ⟨le, ⟨check, sum, eq⟩, digits, tokens, shape, n, ss, lo, hi, few, unique⟩ := h
  have clean : 44 ∉ digits := by
    intro mem
    have bad := (decimal_valid n).1 _ mem
    revert bad; decide
  have splitAt := commas tokens w.signers ss digits clean
  let body := text.take (text.length - 9)
  change body = _ at shape
  have pre : body.take opening.length = opening := by rw [shape, List.append_assoc, List.take_left]
  have post : body.drop opening.length = (digits ++ joined tokens) ++ [41,41] := by
    rw [shape, List.append_assoc, List.drop_left]
  have endText (xs : List UInt8) : (xs ++ [41,41]).reverse.take 2 = ascii "))" := by
    rw [List.reverse_append]; rfl
  have cut (xs : List UInt8) :
      (xs ++ [41,41]).take ((xs ++ [41,41]).length - 2) = xs := by
    rw [List.length_append, show ([41,41] : List UInt8).length = 2 by rfl,
      Nat.add_sub_cancel, List.take_left]
  unfold Spec.Shared.read
  rw [ite_eq_right (Nat.not_lt.mpr le)]
  simp only [sum, Option.bind_eq_bind, Option.bind_some, eq, ne_eq, not_true_eq_false,
    ite_false]
  change (if body.take opening.length ≠ opening ∨
      (body.drop opening.length).reverse.take 2 ≠ ascii "))" then none else _) = _
  rw [pre, post, endText]
  simp only [ne_eq, not_true_eq_false, or_self, ite_false, cut, splitAt, List.headD_cons,
    List.drop_one, List.tail_cons, n, ss, Option.bind_some]
  rw [ite_eq_left ⟨lo, hi, few, unique⟩]



private theorem closes (xs : List UInt8) (h : xs.reverse.take 2 = ascii "))") :
    xs = xs.take (xs.length - 2) ++ [41,41] := by
  have eq := congrArg List.reverse (List.take_append_drop 2 xs.reverse)
  rw [h, List.reverse_append, List.reverse_reverse, List.reverse_drop, List.length_reverse,
    List.reverse_reverse] at eq
  exact eq.symm

private theorem combine (a : List UInt8) (parts : List (List UInt8)) :
    List.intercalate [44] (a :: parts) = a ++ joined parts := by
  induction parts generalizing a with
  | nil => simp [joined, List.intercalate]
  | cons b rest ih =>
    have h : List.intercalate [44] (a :: b :: rest) =
        a ++ 44 :: List.intercalate [44] (b :: rest) := by
      simp [List.intercalate, List.intersperse]
    rw [h, ih]
    rfl

theorem form_of_read (text : List UInt8) (w : Wallet) (h : Spec.Shared.read text = some w) :
    Form text w := by
  unfold Spec.Shared.read at h
  split at h
  · contradiction
  rename_i le
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sum, check, h⟩ := h
  split at h
  · contradiction
  rename_i same
  refine ⟨Nat.le_of_not_gt le, ⟨_, check, not_not.mp same⟩, ?_⟩
  split at h
  · contradiction
  rename_i ends
  simp only [not_or, not_not] at ends
  let body := text.take (text.length - 9)
  let tail := body.drop opening.length
  let inside := tail.take (tail.length - 2)
  have openEq : body.take opening.length = opening := ends.1
  have closeEq := closes tail ends.2
  have eq : body = opening ++ inside ++ [41,41] := by
    have cut := List.take_append_drop opening.length body
    rw [openEq] at cut
    rw [← cut, List.append_assoc]
    exact congrArg (opening ++ ·) closeEq
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨n, dec, ss, parsed, h⟩ := h
  split at h
  swap
  · contradiction
  rename_i valid
  cases Option.some.inj h
  change decimal ((inside.splitOn 44).headD []) = some n at dec
  change ((inside.splitOn 44).drop 1).mapM parseSigner = some ss at parsed
  have together := List.intercalate_splitOn (xs := inside) 44
  cases parts : inside.splitOn 44 with
  | nil => exact False.elim (List.splitOnP_ne_nil _ _ parts)
  | cons ds tokens =>
    rw [parts] at dec parsed together
    rw [combine] at together
    exact ⟨ds, tokens, by rw [← together] at eq; exact eq, dec, parsed, valid⟩

end Proofs.Shared