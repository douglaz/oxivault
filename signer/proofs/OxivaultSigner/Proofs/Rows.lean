import OxivaultSigner.Generated.Pages
import OxivaultSigner.Proofs.Review
import OxivaultSigner.Proofs.Texts
import OxivaultSigner.Spec.Pages

/-! # The rows of the pages -/

open Aeneas Aeneas.Std Result
open core_rs.address (Text)

namespace Proofs.Pages

open Spec

/-! ## Topics

The Rust code goes through a list of topics. Each has a title and rows, and gives the pages for them. A
warning that is not needed is a topic without rows. -/

structure Topic where
  title : List UInt8
  rows : List (List UInt8)

def Topic.pages (topic : Topic) : List Page := pagesOf topic.title topic.rows

def nothing : Topic := ⟨ [], [] ⟩

/-- What a Rust topic stands for. -/
def meaning : core_rs.pages.Topic → Topic
  | .Output number count shown =>
    ⟨ outputTitle number.val count.val (Meaning.destination shown.destination),
      amountText shown.amount.val :: (Meaning.destination shown.destination).rows ⟩
  | .Totals others ourselves fee =>
    ⟨ ascii "Totals", [ascii "To others", amountText others.val, ascii "To you besides change",
        amountText ourselves.val, ascii "Fee", amountText fee.val] ⟩
  | .HighFee fee payments =>
    ⟨ ascii "Warning: high fee", [ascii "The fee is above 5 %", ascii "of what is paid.",
        ascii "Fee", amountText fee.val, ascii "Paid", amountText payments.val] ⟩
  | .OwnAddress =>
    ⟨ ascii "Warning: not change", [ascii "An output pays one of", ascii "your own addresses,",
        ascii "but it is not where", ascii "change should go."] ⟩
  | .NoPayment => ⟨ ascii "Warning: no payment", [ascii "No output pays", ascii "anybody else."] ⟩
  | .Height height => ⟨ ascii "Block height", heightRows height.val ⟩
  | .Delay blocks => ⟨ ascii "Age of the coins", delayRows blocks.val ⟩
  | .Question =>
    ⟨ ascii "Sign this transaction?", [ascii "You have now seen all", ascii "there is to see."] ⟩
  | .Nothing => nothing

/-- The addresses in a topic are texts that can be read. -/
def Good : core_rs.pages.Topic → Prop
  | .Output _ _ shown => Readable shown.destination
  | _ => True

/-! ## One row -/

theorem fixed_spec (letters : Slice U8) (words : List UInt8) (e : Meaning.bytes letters.val = words)
    (room : words.length ≤ 90) : core_rs.pages.fixed letters ⦃ r => Holds r words ⦄ := by
  unfold core_rs.pages.fixed
  step as ⟨ r, h ⟩
  simpa using push_all_spec r letters [] words h e (by simpa using room)

theorem holds_length {t : Text} {s : List UInt8} (h : Holds t s) : s.length ≤ 90 := h.2.1

@[step]
theorem address_rows_spec (whom : Text) (s : List UInt8) (h : Holds whom s) :
    core_rs.pages.address_rows whom ⦃ r => r.val = (cut 16 s).length ⦄ := by
  unfold core_rs.pages.address_rows
  step with as_bytes_spec whom s h as ⟨ b, hb ⟩
  have e : core_rs.pages.ADDRESS_ROW.val = 16 := by simp [core_rs.pages.ADDRESS_ROW]
  step with piece_count_spec b.len core_rs.pages.ADDRESS_ROW (by omega) as ⟨ r, hr ⟩
  rw [hr, e, cut_length, ← hb, bytes_length]; simp

@[step]
theorem path_rows_spec (path : core_rs.derive.KeyPath) :
    core_rs.pages.path_rows path ⦃ r => r.val = (pathRows (Meaning.path path)).length ⦄ := by
  unfold core_rs.pages.path_rows
  step as ⟨ t, h ⟩
  step with as_bytes_spec t _ h as ⟨ b, hb ⟩
  have e : core_rs.pages.PATH_ROW.val = 20 := by simp [core_rs.pages.PATH_ROW]
  step with piece_count_spec b.len core_rs.pages.PATH_ROW (by omega) as ⟨ r, hr ⟩
  rw [hr, e, pathRows, cut_length, ← hb, bytes_length]; simp

theorem getD_map {α β : Type} (f : α → β) (l : List α) (n : Nat) (a : α) (b : β)
    (h : n < l.length) : (l.map f).getD n b = f (l.getD n a) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem piece_length {α : Type} (size n : Nat) (l : List α) (h : n < (cut size l).length) :
    ((cut size l).getD n []).length ≤ size := by
  rw [cut_get h, List.length_take]; exact Nat.min_le_left _ _

theorem address_row_spec (whom : Text) (n : Usize) (s : List UInt8) (h : Holds whom s)
    (inside : n.val < (addressRows s).length) :
    core_rs.pages.address_row whom n ⦃ r => Holds r ((addressRows s).getD n.val []) ⦄ := by
  unfold core_rs.pages.address_row
  simp only [addressRows, List.length_map] at inside ⊢
  have e : core_rs.pages.ADDRESS_ROW.val = 16 := by simp [core_rs.pages.ADDRESS_ROW]
  step with as_bytes_spec whom s h as ⟨ b, hb ⟩
  step with piece_spec b core_rs.pages.ADDRESS_ROW n s hb (by omega) (by omega)
    (by rw [e]; exact inside) as ⟨ t, ht ⟩
  rw [e] at ht
  step with as_bytes_spec t _ ht as ⟨ b', hb' ⟩
  rw [getD_map spaced _ _ [] [] inside]
  have := piece_length 16 n.val s inside
  exact spaced_spec b' _ hb' (by omega)

theorem path_row_spec (path : core_rs.derive.KeyPath) (n : Usize)
    (inside : n.val < (pathRows (Meaning.path path)).length) :
    core_rs.pages.path_row path n ⦃ r =>
      Holds r ((pathRows (Meaning.path path)).getD n.val []) ⦄ := by
  unfold core_rs.pages.path_row
  have e : core_rs.pages.PATH_ROW.val = 20 := by simp [core_rs.pages.PATH_ROW]
  step as ⟨ t, h ⟩
  step with as_bytes_spec t _ h as ⟨ b, hb ⟩
  have := piece_spec b core_rs.pages.PATH_ROW n _ hb (by omega) (by omega)
    (by rw [e]; exact inside)
  rwa [e] at this

/-- The rows of an address and of a path are few. -/
theorem few_rows {whom : Text} {s : List UInt8} (h : Holds whom s) : (addressRows s).length ≤ 6 := by
  have := holds_length h
  simp only [addressRows, List.length_map, cut_length]; omega

theorem few_path_rows (path : core_rs.derive.KeyPath) :
    (pathRows (Meaning.path path)).length ≤ 3 := by
  have := path_length path
  simp only [pathRows, cut_length]; omega

/-- No topic has so many rows that they cannot be counted. -/
def Countable (rows : Nat) : Prop := rows ≤ Usize.max / 8 + 10

theorem row_count_spec (topic : core_rs.pages.Topic) (good : Good topic) :
    core_rs.pages.row_count topic ⦃ r =>
      r.val = (meaning topic).rows.length ∧ Countable r.val ⦄ := by
  unfold core_rs.pages.row_count
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  rcases topic with ⟨ number, count, amount, d ⟩ | _ | _ | _ | _ | _ | _ | _
  · simp only [Good] at good
    simp only [meaning, List.length_cons]
    rcases d with path | ⟨ path, whom ⟩ | whom | data
    · have := few_path_rows path
      simp only [Meaning.destination, Destination.rows, List.length_cons]
      step as ⟨ i, h1 ⟩
      step as ⟨ r, h2 ⟩
      exact ⟨ by omega, by simp only [Countable]; omega ⟩
    · obtain ⟨ s, h ⟩ := good
      have := few_path_rows path
      have := few_rows h
      simp only [Meaning.destination, Destination.rows, List.length_append, holds_text h]
      simp only [addressRows, List.length_map] at *
      step with address_rows_spec whom s h as ⟨ i, h1 ⟩
      step as ⟨ i1, h2 ⟩
      step as ⟨ i2, h3 ⟩
      step as ⟨ r, h4 ⟩
      exact ⟨ by omega, by simp only [Countable]; omega ⟩
    · obtain ⟨ s, h ⟩ := good
      have := few_rows h
      simp only [Meaning.destination, Destination.rows, holds_text h]
      simp only [addressRows, List.length_map] at *
      step with address_rows_spec whom s h as ⟨ i, h1 ⟩
      step as ⟨ r, h2 ⟩
      exact ⟨ by omega, by simp only [Countable]; omega ⟩
    · simp only [Meaning.destination, Destination.rows, List.length_cons, dataRows, List.length_map,
        cut_length, bytes_length]
      have e : core_rs.pages.DATA_ROW.val = 8 := by simp [core_rs.pages.DATA_ROW]
      have len : data.length ≤ Usize.max := data.property
      have same : data.val.length = data.length := rfl
      step with piece_count_spec data.len core_rs.pages.DATA_ROW (by omega) as ⟨ i, h1 ⟩
      rw [e] at h1
      simp only [Slice.len_val] at h1
      step as ⟨ r, h2 ⟩
      exact ⟨ by omega, by simp only [Countable]; omega ⟩
  all_goals simp [meaning, nothing, heightRows, delayRows, Countable]

/-- A row that `s :: rows` has behind the first one. -/
theorem getD_next (a : List UInt8) (l : List (List UInt8)) (n k : Nat) (h : n = k + 1) :
    (a :: l).getD n [] = l.getD k [] := by subst h; rfl

/-- Goes through the rows of a topic that has few. -/
macro "each_row" i:ident inside:ident : tactic => `(tactic| (
  simp only [meaning, heightRows, delayRows, List.length_cons, List.length_nil] at $inside:ident ⊢
  rcases e : ($i).val with _ | _ | _ | _ | _ | _ | n <;>
    simp only [lift, Std.bind_ok, List.getD_cons_zero, List.getD_cons_succ] <;>
    try (exfalso; omega)))

/-- A row that is always the same. -/
macro "always" words:str : tactic =>
  `(tactic| exact fixed_spec _ (ascii $words) (by rfl) (by simp [ascii]))

theorem output_row_spec (shown : core_rs.review.Shown) (i : Usize)
    (good : Readable shown.destination)
    (inside : i.val < (Meaning.destination shown.destination).rows.length + 1) :
    core_rs.pages.output_row shown i ⦃ r => Holds r
      ((amountText shown.amount.val :: (Meaning.destination shown.destination).rows).getD i.val []) ⦄ := by
  obtain ⟨ amount, d ⟩ := shown
  unfold core_rs.pages.output_row
  split
  · rename_i zero
    subst zero
    exact amount_text_spec amount
  rename_i zero
  have pos : i.val ≠ 0 := fun e => zero (UScalar.eq_of_val_eq (by simpa using e))
  have step1 := getD_next (amountText amount.val) (Meaning.destination d).rows i.val (i.val - 1)
    (by omega)
  simp only at step1 inside good ⊢
  rw [step1]
  rcases d with path | ⟨ path, whom ⟩ | whom | data
  · simp only [Meaning.destination, Destination.rows, List.length_cons] at inside ⊢
    split
    · rename_i one
      subst one
      simp only [lift, Std.bind_ok]
      always "comes back to you at"
    · rename_i one
      have one : i.val ≠ 1 := fun e => one (UScalar.eq_of_val_eq (by simpa using e))
      step as ⟨ n, hn ⟩
      rw [getD_next _ _ (i.val - 1) n.val (by scalar_tac)]
      exact path_row_spec path n (by scalar_tac)
  · obtain ⟨ s, h ⟩ := good
    simp only [Meaning.destination, Destination.rows, holds_text h, List.length_append] at inside ⊢
    step with address_rows_spec whom s h as ⟨ rows, h1 ⟩
    have h1 : rows.val = (addressRows s).length := by simpa [addressRows] using h1
    step as ⟨ n, h2 ⟩
    have h2 : n.val = i.val - 1 := by scalar_tac
    rw [← h2]
    split
    · rename_i first
      have first : n.val < (addressRows s).length := by rw [← h1]; scalar_tac
      rw [List.getD_append _ _ _ _ first]
      exact address_row_spec whom n s h first
    · rename_i second
      have second : (addressRows s).length ≤ n.val := by rw [← h1]; scalar_tac
      step as ⟨ k, h3 ⟩
      have h3 : k.val = n.val - rows.val := by scalar_tac
      rw [List.getD_append_right _ _ _ _ second, ← h1, ← h3]
      exact path_row_spec path k (by omega)
  · obtain ⟨ s, h ⟩ := good
    simp only [Meaning.destination, Destination.rows, holds_text h] at inside ⊢
    step as ⟨ n, h2 ⟩
    have h2 : n.val = i.val - 1 := by scalar_tac
    rw [← h2]
    exact address_row_spec whom n s h (by omega)
  · simp only [Meaning.destination, Destination.rows, List.length_cons] at inside ⊢
    split
    · rename_i one
      subst one
      simp only [lift, Std.bind_ok]
      always "is lost, with data"
    · rename_i one
      have one : i.val ≠ 1 := fun e => one (UScalar.eq_of_val_eq (by simpa using e))
      step as ⟨ n, hn ⟩
      have hn : n.val = i.val - 2 := by scalar_tac
      rw [getD_next _ _ (i.val - 1) n.val (by omega)]
      simp only [dataRows, List.length_map] at inside ⊢
      have inside : n.val < (cut 8 (Meaning.bytes data.val)).length := by omega
      step with hex_piece_spec data n inside as ⟨ t, ht ⟩
      step with as_bytes_spec t _ ht as ⟨ b, hb ⟩
      rw [getD_map (fun b => spaced (hex b)) _ _ [] [] inside]
      have := piece_length 8 n.val _ inside
      exact spaced_spec b _ hb (by rw [hex_length]; omega)

theorem row_spec (topic : core_rs.pages.Topic) (i : Usize) (good : Good topic) :
    core_rs.pages.row topic i ⦃ r => Holds r ((meaning topic).rows.getD i.val []) ⦄ := by
  unfold core_rs.pages.row
  step with row_count_spec topic good as ⟨ count, h, _ ⟩
  split
  · rename_i behind
    have behind : count.val ≤ i.val := by scalar_tac
    rw [List.getD_eq_default _ _ (by omega)]
    step as ⟨ r, h' ⟩
    exact h'
  rename_i inside
  have inside : i.val < (meaning topic).rows.length := by rw [← h]; scalar_tac
  clear h
  rcases topic with ⟨ number, total, shown ⟩ | ⟨ others, ourselves, fee ⟩ | ⟨ fee, payments ⟩ | _ | _ | height | blocks | _ | _
  · exact output_row_spec shown i good (by simpa [meaning] using inside)
  · each_row i inside
    · always "To others"
    · exact amount_text_spec others
    · always "To you besides change"
    · exact amount_text_spec ourselves
    · always "Fee"
    · exact amount_text_spec fee
  · each_row i inside
    · always "The fee is above 5 %"
    · always "of what is paid."
    · always "Fee"
    · exact amount_text_spec fee
    · always "Paid"
    · exact amount_text_spec payments
  · each_row i inside
    · always "An output pays one of"
    · always "your own addresses,"
    · always "but it is not where"
    · always "change should go."
  · each_row i inside
    · always "No output pays"
    · always "anybody else."
  · each_row i inside
    · always "The network accepts"
    · always "this payment only"
    · always "after block"
    · step as ⟨ text, ht ⟩
      apply WP.spec_mono (push_number_spec text _ [] ht (by simp))
      intro r h
      simpa only [List.nil_append, U32.cast_U64_val_eq] using h
    · always "If it has not arrived"
    · always "do not pay again."
  · each_row i inside
    · always "This payment may wait"
    · always "until one coin has"
    · step as ⟨ text, ht ⟩
      apply WP.spec_mono (push_number_spec text _ [] ht (by simp))
      intro r h
      simpa only [List.nil_append, U32.cast_U64_val_eq] using h
    · always "confirmations."
    · always "If it has not arrived"
    · always "do not pay again."
  · each_row i inside
    · always "You have now seen all"
    · always "there is to see."
  · simp [meaning, nothing] at inside

theorem usize_as_u64 (n : Usize) : (UScalar.cast .U64 n).val = n.val := by
  rw [UScalar.cast_val_eq]
  have := n.hBounds
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.numBits, h] at this ⊢ <;> omega

theorem title_spec (topic : core_rs.pages.Topic) :
    core_rs.pages.title topic ⦃ r => Holds r (meaning topic).title ⦄ := by
  unfold core_rs.pages.title
  step as ⟨ text, h0 ⟩
  rcases topic with ⟨ number, total, amount, d ⟩ | _ | _ | _ | _ | _ | _ | _ | _
  · have l1 := decimal_length (UScalar.cast .U64 number)
    have l2 := decimal_length (UScalar.cast .U64 total)
    have c1 : (UScalar.cast .U64 number).val = number.val := usize_as_u64 number
    have c2 : (UScalar.cast .U64 total).val = total.val := usize_as_u64 total
    rw [c1] at l1
    rw [c2] at l2
    simp only [lift, Std.bind_ok]
    refine then_words (ascii "Output ") h0 (by rfl) (by simp [ascii]) fun text1 h1 => ?_
    step with push_number_spec text1 _ _ h1 (by simp [ascii]) as ⟨ text2, h2 ⟩
    rw [c1] at h2
    refine then_words (ascii " of ") h2 (by rfl) (by simp [ascii]; omega) fun text3 h3 => ?_
    step with push_number_spec text3 _ _ h3 (by simp [ascii]; omega) as ⟨ text4, h4 ⟩
    rw [c2] at h4
    have last (letters : Slice U8) (word : List UInt8)
        (e : Meaning.bytes letters.val = ascii ": " ++ word) (short : word.length ≤ 8) :
        core_rs.texts.push_all text4 letters ⦃ r => Holds r (ascii "Output " ++ decimal number.val ++
          ascii " of " ++ decimal total.val ++ ascii ": " ++ word) ⦄ := by
      apply WP.spec_mono (push_all_spec text4 letters _ _ h4 e (by simp [ascii]; omega))
      intro r h
      simpa only [List.nil_append, List.append_assoc] using h
    rcases d with path | ⟨ path, whom ⟩ | whom | data
    · exact last _ (ascii "change") (by rfl) (by simp [ascii])
    · exact last _ (ascii "yourself") (by rfl) (by simp [ascii])
    · exact last _ (ascii "payment") (by rfl) (by simp [ascii])
    · exact last _ (ascii "data") (by rfl) (by simp [ascii])
  all_goals simp only [lift, Std.bind_ok]
  · exact push_all_spec text _ [] (ascii "Totals") h0 (by rfl) (by simp [ascii])
  · exact push_all_spec text _ [] (ascii "Warning: high fee") h0 (by rfl) (by simp [ascii])
  · exact push_all_spec text _ [] (ascii "Warning: not change") h0 (by rfl) (by simp [ascii])
  · exact push_all_spec text _ [] (ascii "Warning: no payment") h0 (by rfl) (by simp [ascii])
  · exact push_all_spec text _ [] (ascii "Block height") h0 (by rfl) (by simp [ascii])
  · exact push_all_spec text _ [] (ascii "Age of the coins") h0 (by rfl) (by simp [ascii])
  · exact push_all_spec text _ [] (ascii "Sign this transaction?") h0 (by rfl) (by simp [ascii])
  · simpa [meaning, nothing] using h0

end Proofs.Pages
