import OxivaultSigner.Generated.WordList
import OxivaultSigner.Spec.Bip39
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-!
# The word list

The Rust table holds the words of the specification, each as one number. Lean's kernel compares the
two lists.
-/

open Aeneas Aeneas.Std core_rs Lean Meta Elab Term
open Spec.Bip39 (wordRows wordsOf wordList)

namespace Proofs

set_option maxRecDepth 100000 in
/-- The rows as lists of characters, which are easier for the kernel than strings. -/
def rowLetters : List (List Char) := by_elab do
  let some rows := (← getConstInfo ``wordRows).value? | failure
  let some (_, rows) := (← zetaReduce rows).listLit? | failure
  return toExpr (rows.filterMap fun | .lit (.strVal s) => some s.toList | _ => none)

set_option maxRecDepth 100000 in
theorem rows_are : wordRows = rowLetters.map String.ofList := rfl

theorem list_is : wordList = rowLetters.flatMap wordsOf := by
  simp only [wordList, rows_are, List.flatMap_map, String.toList_ofList]

@[simp] theorem wordList_length : wordList.length = 2048 := by
  rw [list_is]; decide +kernel

/-- A word as one number, as in the Rust table. -/
def pack (word : List UInt8) : Nat := word.foldl (fun n b => n * 256 + b.toNat) 0

/-- The table has the words in the same order. -/
theorem table_is : (word_list.WORDS.val.flatMap (·.val)).map (·.val) = wordList.map pack := by
  rw [list_is]
  simp only [word_list.WORDS, Array.make]
  decide +kernel

/-- No word has a zero byte, a space or more than eight letters. -/
theorem word_shape : ∀ word ∈ wordList,
    0 ∉ word ∧ 0x20 ∉ word ∧ word.length ≤ 8 ∧ pack word < 2 ^ 64 - 1 := by
  rw [list_is]; decide +kernel

/-- The list is in the order of the alphabet, so no word is in it twice. -/
theorem wordList_nodup : wordList.Nodup := by
  have sorted : (wordList.map fun w => pack w * 256 ^ (8 - w.length)).IsChain (· < ·) := by
    rw [list_is]; decide +kernel
  exact List.Pairwise.of_map _ (fun a b h e => h (by rw [e]))
    ((List.isChain_iff_pairwise.mp sorted).imp fun h => Nat.ne_of_lt h)

/-- The word at place `n` of the table. -/
theorem table_get (n : Nat) (h : n < 2048) (row : Array U64 32#usize)
    (h_row : word_list.WORDS.val[n / 32]? = some row) :
    ∃ x, row.val[n % 32]? = some x ∧ x.val = pack (wordList[n]'(by simpa using h)) := by
  have flat : ∀ (rows : List (Array U64 32#usize)) (n : Nat) (row : Array U64 32#usize),
      rows[n / 32]? = some row → (rows.flatMap (·.val))[n]? = row.val[n % 32]? := by
    intro rows
    induction rows with
    | nil => intro n row h; simp at h
    | cons first rows ih =>
      intro n row h
      rw [List.flatMap_cons]
      by_cases small : n < 32
      · rw [Nat.div_eq_of_lt small] at h
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        rw [List.getElem?_append_left (by simpa using small), h, Nat.mod_eq_of_lt small]
      · obtain ⟨ m, rfl ⟩ : ∃ m, n = m + 32 := ⟨ n - 32, by omega ⟩
        rw [Nat.add_div_right _ (by omega)] at h
        rw [List.getElem?_append_right (by simp), Nat.add_mod_right]
        simpa using ih m row (by simpa using h)
  have all := congrArg (·[n]?) table_is
  simp only [List.getElem?_map, flat _ _ _ h_row] at all
  rw [List.getElem?_eq_getElem (l := wordList) (by simpa using h)] at all
  rw [List.getElem?_eq_getElem (by simp; omega)] at all ⊢
  exact ⟨ _, rfl, by simpa using all ⟩

end Proofs
