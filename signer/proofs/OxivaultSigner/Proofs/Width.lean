import OxivaultSigner.Proofs.Apart

/-! # Every page fits on the screen -/

namespace Proofs.Pages

open Spec

theorem decimal_short {k n : Nat} (h : n < 10 ^ (k + 1)) : (decimal n).length ≤ k + 1 := by
  induction k generalizing n with
  | zero => rw [decimal, if_pos (by simpa using h)]; simp
  | succ k ih =>
    rw [decimal]
    split_ifs
    · simp
    · have := ih (n := n / 10) (by rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact h)
      simp only [List.length_append, List.length_singleton]; omega

theorem amount_fits {n : Nat} (h : n ≤ maxMoney) : (amountText n).length ≤ 21 := by
  have : (decimal (n / 100000000)).length ≤ 8 := decimal_short (k := 7) (by
    simp only [maxMoney] at h; omega)
  have a : (ascii ".").length = 1 := rfl
  have b : (ascii " BTC").length = 4 := rfl
  simp only [amountText, List.length_append, lastDigits_length, a, b]
  omega

theorem address_fits (text : List UInt8) : ∀ row ∈ addressRows text, row.length ≤ 21 := by
  intro row mem
  obtain ⟨ piece, in_cut, rfl ⟩ := List.mem_map.mp mem
  have := (of_cut in_cut).1
  have := spaced_length piece
  omega

theorem path_fits (path : KeyPath) : ∀ row ∈ pathRows path, row.length ≤ 21 :=
  fun _ mem => (of_cut mem).1.trans (by decide)

theorem data_fits (data : List UInt8) : ∀ row ∈ dataRows data, row.length ≤ 21 := by
  intro row mem
  obtain ⟨ piece, in_cut, rfl ⟩ := List.mem_map.mp mem
  have := (of_cut in_cut).1
  have := spaced_length (hex piece)
  rw [hex_length] at this
  omega

theorem destination_fits (d : Destination) : ∀ row ∈ d.rows, row.length ≤ 21 := by
  rcases d with p | ⟨ p, a ⟩ | a | b
  · exact List.forall_mem_cons.mpr ⟨ by decide, path_fits p ⟩
  · exact List.forall_mem_append.mpr ⟨ address_fits a, path_fits p ⟩
  · exact address_fits a
  · exact List.forall_mem_cons.mpr ⟨ by decide, data_fits b ⟩

/-- A title has at most 26 characters. There are at most six rows, of at most 21 characters. -/
def Fits (page : Page) : Prop :=
  page.title.length ≤ 26 ∧ page.rows.length ≤ 6 ∧ ∀ row ∈ page.rows, row.length ≤ 21

theorem pagesOf_fits {title : List UInt8} {rows : List (List UInt8)} (h : title.length ≤ 26)
    (h' : ∀ row ∈ rows, row.length ≤ 21) : ∀ page ∈ pagesOf title rows, Fits page := by
  intro page mem
  obtain ⟨ piece, in_cut, rfl ⟩ := List.mem_map.mp mem
  exact ⟨ h, (of_cut in_cut).1, fun row m => h' row ((of_cut in_cut).2 row m) ⟩

theorem title_fits {number count : Nat} (d : Destination) (h : number ≤ maxOutputs)
    (h' : count ≤ maxOutputs) : (outputTitle number count d).length ≤ 26 := by
  have few : maxOutputs = 64 := rfl
  have h1 := decimal_short (k := 1) (n := number) (by omega)
  have h2 := decimal_short (k := 1) (n := count) (by omega)
  have a : (ascii "Output ").length = 7 := rfl
  have b : (ascii " of ").length = 4 := rfl
  have c : (ascii ": ").length = 2 := rfl
  have w : d.word.length ≤ 8 := by rcases d with _ | _ | _ | _ <;> simp only [Destination.word] <;> decide
  simp only [outputTitle, List.length_append, a, b, c]
  omega

theorem all_fit {told : Told} (few : told.outputs.length ≤ maxOutputs)
    (amounts : ∀ o ∈ told.outputs, o.1 ≤ maxMoney)
    (totals : told.others + told.ourselves ≤ maxMoney)
    (fee : told.fee ≤ maxMoney) (height : told.lockHeight < 500000000)
    (delay : told.delay < 65536) :
    ∀ page ∈ told.pages, Fits page := by
  simp only [Told.pages, List.forall_mem_append]
  refine ⟨ ⟨ ⟨ ⟨ ⟨ ?_, ?_ ⟩, ?_ ⟩, ?_ ⟩, ?_ ⟩, ?_ ⟩
  · intro page mem
    obtain ⟨ ⟨ ⟨ a, d ⟩, i ⟩, m, mem ⟩ := List.mem_flatMap.mp mem
    have at_i := List.mem_zipIdx_iff_getElem?.mp m
    obtain ⟨ lt, - ⟩ := List.getElem?_eq_some_iff.mp at_i
    exact pagesOf_fits (title_fits d (by simp only at lt ⊢; omega) few)
      (List.forall_mem_cons.mpr
        ⟨ amount_fits (amounts _ (List.mem_of_getElem? at_i)), destination_fits d ⟩) page mem
  · refine pagesOf_fits (by decide) ?_
    simp only [List.forall_mem_cons]
    exact ⟨ by decide, amount_fits (by omega), by decide, amount_fits (by omega), by decide,
      amount_fits fee, by simp ⟩
  · simp only [Told.warnings, List.forall_mem_append]
    refine ⟨ ⟨ ?_, ?_ ⟩, ?_ ⟩ <;> split_ifs <;> try simp only [List.not_mem_nil, false_imp_iff, implies_true]
    · refine pagesOf_fits (by decide) ?_
      simp only [List.forall_mem_cons]
      exact ⟨ by decide, by decide, by decide, amount_fits fee, by decide,
        amount_fits (by simp only [Told.payments]; split <;> omega), by simp ⟩
    · exact pagesOf_fits (by decide) (by decide)
    · exact pagesOf_fits (by decide) (by decide)
  · unfold heightPages
    split
    · simp
    refine pagesOf_fits (by decide) ?_
    have := decimal_short (k := 8) (n := told.lockHeight) (by omega)
    simp only [heightRows, List.forall_mem_cons]
    exact ⟨ by decide, by decide, by decide, by omega, by decide, by decide, by simp ⟩
  · unfold delayPages
    split
    · simp
    refine pagesOf_fits (by decide) ?_
    have := decimal_short (k := 4) (n := told.delay) (by omega)
    simp only [delayRows, List.forall_mem_cons]
    exact ⟨ by decide, by decide, by omega, by decide, by decide, by decide, by simp ⟩
  · exact pagesOf_fits (by decide) (by decide)

end Proofs.Pages
