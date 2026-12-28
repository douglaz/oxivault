import OxivaultSigner.Proofs.Pages
import OxivaultSigner.Spec.Pages

/-!
# Different values have different texts

All of this is about the specification only.
-/

namespace Proofs.Pages

open Spec

/-! ## Taking lists apart -/

/-- Two lists with a separator: what is before it, and what is from there on. -/
theorem split_apart {α : Type} (P : α → Prop) {a a' b b' : List α} (h : a ++ b = a' ++ b')
    (ha : ∀ x ∈ a, P x) (ha' : ∀ x ∈ a', P x) (hb : ∀ x ∈ b.head?, ¬ P x)
    (hb' : ∀ x ∈ b'.head?, ¬ P x) : a = a' ∧ b = b' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => exact ⟨ rfl, h ⟩
    | cons x a' =>
      simp only [List.nil_append, List.cons_append] at h
      exact absurd (ha' x List.mem_cons_self) (hb x (by simp [h]))
  | cons x a ih =>
    cases a' with
    | nil =>
      simp only [List.nil_append, List.cons_append] at h
      exact absurd (ha x List.mem_cons_self) (hb' x (by simp [← h]))
    | cons y a' =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨ rfl, h ⟩ := h
      obtain ⟨ rfl, rfl ⟩ := ih h (fun x m => ha x (List.mem_cons_of_mem _ m))
        (fun x m => ha' x (List.mem_cons_of_mem _ m))
      exact ⟨ rfl, rfl ⟩

theorem cut_flatten {α : Type} (size : Nat) (pos : 0 < size) (l : List α) :
    (cut size l).flatten = l := by
  have pieces (k : Nat) :
      ((List.range k).map fun i => (l.drop (size * i)).take size).flatten = l.take (size * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih, Nat.mul_succ, List.take_add]
      simp
  rw [cut, pieces]
  apply List.take_of_length_le
  have h1 := Nat.div_add_mod (l.length + size - 1) size
  have h2 := Nat.mod_lt (l.length + size - 1) pos
  omega

theorem cut_injective {α : Type} {size : Nat} (pos : 0 < size) {l l' : List α}
    (h : cut size l = cut size l') : l = l' := by
  rw [← cut_flatten size pos l, h, cut_flatten size pos l']

theorem no_piece {α : Type} {l : List α} (h : cut 6 l = []) : l = [] := by
  rw [← cut_flatten 6 (by decide) l, h]; rfl

/-- What is in a piece is in the list. -/
theorem of_cut {α : Type} {size : Nat} {l piece : List α} (h : piece ∈ cut size l) :
    piece.length ≤ size ∧ ∀ x ∈ piece, x ∈ l := by
  simp only [cut, List.mem_map] at h
  obtain ⟨ i, -, rfl ⟩ := h
  exact ⟨ by rw [List.length_take]; omega, fun x m => List.mem_of_mem_drop (List.mem_of_mem_take m) ⟩

/-! ## Numbers and amounts -/

def isDigit (c : UInt8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

theorem digit_value {d : Nat} (h : d < 10) : (digit d).toNat = 48 + d := by
  simp only [digit, UInt8.toNat_ofNat']; omega

theorem digit_isDigit {d : Nat} (h : d < 10) : isDigit (digit d) := by
  rw [isDigit, digit_value h]; omega

theorem decimal_digits (n : Nat) : ∀ c ∈ decimal n, isDigit c := by
  induction n using decimal.induct with
  | case1 n h => rw [decimal, if_pos h]; simpa using digit_isDigit h
  | case2 n h ih =>
    rw [decimal, if_neg h]
    intro c mem
    rcases List.mem_append.mp mem with mem | mem
    · exact ih c mem
    · rw [List.mem_singleton.mp mem]; exact digit_isDigit (Nat.mod_lt _ (by decide))

/-- Reading the digits gives the number back. -/
def value (digits : List UInt8) : Nat := digits.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

theorem value_decimal (n : Nat) : value (decimal n) = n := by
  induction n using decimal.induct with
  | case1 n h => rw [decimal, if_pos h]; simp [value, digit_value h]
  | case2 n h ih =>
    rw [decimal, if_neg h, value, List.foldl_append]
    change 10 * value (decimal (n / 10)) + ((digit (n % 10)).toNat - 48) = n
    rw [ih, digit_value (Nat.mod_lt _ (by decide))]; omega

theorem decimal_injective {n n' : Nat} (h : decimal n = decimal n') : n = n' := by
  rw [← value_decimal n, h, value_decimal]

theorem lastDigits_injective {count n n' : Nat} (h : lastDigits count n = lastDigits count n') :
    n % 10 ^ count = n' % 10 ^ count := by
  induction count generalizing n n' with
  | zero => simp [Nat.mod_one]
  | succ count ih =>
    obtain ⟨ h1, h2 ⟩ := List.append_inj' h rfl
    have h1 := ih h1
    have h2 := congrArg UInt8.toNat (List.singleton_inj.mp h2)
    rw [digit_value (Nat.mod_lt _ (by decide)), digit_value (Nat.mod_lt _ (by decide))] at h2
    rw [Nat.pow_succ', Nat.mod_mul, Nat.mod_mul, h1]; omega

/-- Behind a number comes something that is not a digit. -/
theorem decimal_then {n n' : Nat} {b b' : List UInt8} (h : decimal n ++ b = decimal n' ++ b')
    (hb : ∀ x ∈ b.head?, ¬ isDigit x) (hb' : ∀ x ∈ b'.head?, ¬ isDigit x) : n = n' ∧ b = b' := by
  obtain ⟨ h1, h2 ⟩ := split_apart isDigit h (decimal_digits n) (decimal_digits n') hb hb'
  exact ⟨ decimal_injective h1, h2 ⟩

theorem point : ascii "." = [46] := rfl

theorem amountText_injective {n n' : Nat} (h : amountText n = amountText n') : n = n' := by
  simp only [amountText, point, List.append_assoc] at h
  obtain ⟨ h1, h2 ⟩ := decimal_then h (by simp [isDigit]) (by simp [isDigit])
  have h3 := lastDigits_injective (List.append_cancel_right (List.append_cancel_left h2))
  norm_num at h3
  omega

/-! ## Paths -/

theorem pathText_injective {p p' : KeyPath} (h : pathText p = pathText p') : p = p' := by
  obtain ⟨ account, change, index, kind ⟩ := p
  obtain ⟨ account', change', index', kind' ⟩ := p'
  have same : kind = kind' := by
    have fourth := congrArg (fun l => l[3]?) h
    cases kind <;> cases kind' <;> first | rfl | contradiction | simp [pathText, ascii] at fourth
  subst kind'
  simp only [pathText, List.append_assoc] at h
  have letter : ascii "h/" = [104, 47] := rfl
  obtain ⟨ rfl, h ⟩ := decimal_then (List.append_cancel_left h) (by simp [letter, isDigit])
    (by simp [letter, isDigit])
  have h := List.append_cancel_left h
  have one : ascii "1/" = [49, 47] := rfl
  have zero : ascii "0/" = [48, 47] := rfl
  cases change <;> cases change' <;> simp [one, zero] at h <;> simp [decimal_injective h]

/-! ## Rows -/

/-- Without the spaces. -/
def unspaced : List UInt8 → List UInt8
  | a :: b :: c :: d :: _ :: rest => a :: b :: c :: d :: unspaced rest
  | few => few

theorem unspaced_spaced (l : List UInt8) : unspaced (spaced l) = l := by
  induction l using spaced.induct with
  | case1 a b c d e rest ih =>
    have space : ascii " " = [32] := rfl
    simp [spaced, space, unspaced, ih]
  | case2 few h =>
    rcases few with _ | ⟨ a, _ | ⟨ b, _ | ⟨ c, _ | ⟨ d, _ | ⟨ e, l ⟩ ⟩ ⟩ ⟩ ⟩
    case cons.cons.cons.cons.cons => exact absurd rfl (h _ _ _ _ _ _)
    all_goals rfl

theorem spaced_injective : Function.Injective spaced := fun l l' h => by
  rw [← unspaced_spaced l, h, unspaced_spaced]

theorem of_spaced (l : List UInt8) : ∀ c ∈ spaced l, c = 32 ∨ c ∈ l := by
  induction l using spaced.induct with
  | case1 a b c d e rest ih =>
    have space : ascii " " = [32] := rfl
    intro x mem
    simp only [spaced, space, List.cons_append, List.nil_append, List.mem_cons] at mem
    rcases mem with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · rcases ih x h with h | h
      · exact .inl h
      · exact .inr (by simp only [List.mem_cons] at h ⊢; tauto)
  | case2 few h =>
    rcases few with _ | ⟨ a, _ | ⟨ b, _ | ⟨ c, _ | ⟨ d, _ | ⟨ e, l ⟩ ⟩ ⟩ ⟩ ⟩
    case cons.cons.cons.cons.cons => exact absurd rfl (h _ _ _ _ _ _)
    all_goals exact fun x h => .inr h

theorem addressRows_injective {a a' : List UInt8} (h : addressRows a = addressRows a') : a = a' :=
  cut_injective (by decide) (List.map_injective_iff.mpr spaced_injective h)

theorem pathRows_injective {p p' : KeyPath} (h : pathRows p = pathRows p') : p = p' :=
  pathText_injective (cut_injective (by decide) h)

theorem hexDigits_injective : ∀ i j : Fin 16,
    (ascii "0123456789abcdef")[i.val]! = (ascii "0123456789abcdef")[j.val]! → i = j := by decide

theorem hex_injective : Function.Injective hex := by
  intro l l' h
  have digit_same {i j : Nat} (hi : i < 16) (hj : j < 16)
      (h : (ascii "0123456789abcdef")[i]! = (ascii "0123456789abcdef")[j]!) : i = j :=
    congrArg Fin.val (hexDigits_injective ⟨ i, hi ⟩ ⟨ j, hj ⟩ h)
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons b l' => simp [hex] at h
  | cons b l ih =>
    cases l' with
    | nil => simp [hex] at h
    | cons b' l' =>
      simp only [hex, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.cons.injEq] at h
      obtain ⟨ h1, h2, h3 ⟩ := h
      have := b.toNat_lt
      have := b'.toNat_lt
      have h1 := digit_same (by omega) (by omega) h1
      have h2 := digit_same (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h2
      rw [ih h3, UInt8.toNat_inj.mp (show b.toNat = b'.toNat by omega)]

theorem dataRows_injective {d d' : List UInt8} (h : dataRows d = dataRows d') : d = d' :=
  cut_injective (by decide)
    (List.map_injective_iff.mpr (spaced_injective.comp hex_injective) h)

/-! ## Addresses have no slash, so the rows of a path behind them can be told apart -/

def Slash (l : List UInt8) : Prop := 47 ∈ l

theorem get_default {l : List UInt8} (h : ¬ Slash l) (i : Nat) : l[i]! ≠ 47 := by
  rw [List.getElem!_eq_getElem?_getD]
  intro e
  rcases at_i : l[i]? with _ | c <;> rw [at_i] at e
  · exact absurd e (by decide)
  · exact h (List.mem_of_getElem? (at_i.trans (congrArg some e)))

theorem base58_no_slash (bytes : List UInt8) : ¬ Slash (base58 bytes) := by
  have alphabet : ¬ Slash base58Alphabet := by unfold Slash; decide
  simp only [base58, Slash, List.mem_append, List.mem_map, not_or, not_exists, not_and]
  exact ⟨ fun _ _ => get_default alphabet 0, fun d _ => get_default alphabet d ⟩

theorem address_no_slash {script text : List UInt8} (h : IsAddress script text) : ¬ Slash text := by
  rcases h with ⟨ _, -, -, rfl ⟩ | ⟨ _, -, -, rfl ⟩ | ⟨ version, program, -, -, rfl ⟩
  · exact base58_no_slash _
  · exact base58_no_slash _
  · have charset : ¬ Slash bech32Charset := by unfold Slash; decide
    have start : ¬ Slash (ascii "tb" ++ ascii "1") := by unfold Slash; decide
    intro slash
    rcases List.mem_append.mp slash with m | m
    · exact start m
    · obtain ⟨ d, -, e ⟩ := List.mem_map.mp m
      exact get_default charset d e

theorem addressRows_no_slash {text : List UInt8} (h : ¬ Slash text) :
    ∀ row ∈ addressRows text, ¬ Slash row := by
  intro row mem slash
  obtain ⟨ piece, in_cut, rfl ⟩ := List.mem_map.mp mem
  rcases of_spaced piece _ slash with e | m
  · exact absurd e (by decide)
  · exact h ((of_cut in_cut).2 _ m)

theorem pathRows_slash (path : KeyPath) : ∀ row ∈ (pathRows path).head?, ¬ ¬ Slash row := by
  have start : ascii "m/84h/1h/" = [109, 47, 56, 52, 104, 47, 49, 104, 47] := rfl
  obtain ⟨ rest, e ⟩ : ∃ rest, pathText path = 109 :: 47 :: rest := by
    have other : ascii "m/86h/1h/" = [109, 47, 56, 54, 104, 47, 49, 104, 47] := rfl
    cases h : path.taproot <;> simp [pathText, start, other, h]
  intro row mem
  obtain ⟨ k, hk ⟩ : ∃ k, (rest.length + 1 + 1 + 20 - 1) / 20 = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [pathRows, e, cut, List.length_cons, hk, List.range_succ_eq_map, List.map_cons,
    List.head?_cons, Option.mem_some_iff] at mem
  subst mem
  simp [Slash]

/-- The address in a destination has no slash. -/
def Destination.Plain : Destination → Prop
  | .own _ text | .address text => ¬ Slash text
  | _ => True

/-- The word in the title and the rows below it say where an output goes. -/
theorem destination_injective {d d' : Destination} (h : Destination.Plain d) (h' : Destination.Plain d')
    (word : d.word = d'.word) (rows : d.rows = d'.rows) : d = d' := by
  rcases d with p | ⟨ p, a ⟩ | a | b <;> rcases d' with p' | ⟨ p', a' ⟩ | a' | b' <;>
    first
    | exact absurd word (by simp only [Destination.word]; decide)
    | skip
  · rw [pathRows_injective (List.cons.inj rows).2]
  · obtain ⟨ h1, h2 ⟩ := split_apart (fun row => ¬ Slash row) rows (addressRows_no_slash h)
      (addressRows_no_slash h') (pathRows_slash p) (pathRows_slash p')
    rw [addressRows_injective h1, pathRows_injective h2]
  · rw [addressRows_injective rows]
  · rw [dataRows_injective (List.cons.inj rows).2]

/-! ## The pages say what the review tells -/

theorem pagesOf_injective {title title' : List UInt8} {rows rows' : List (List UInt8)}
    (some_row : rows ≠ []) (h : pagesOf title rows = pagesOf title' rows') :
    title = title' ∧ rows = rows' := by
  have r (t : List UInt8) (l : List (List UInt8)) : (pagesOf t l).map Page.rows = cut 6 l := by
    rw [pagesOf, List.map_map]; exact List.map_id _
  have rows_same : rows = rows' :=
    cut_injective (size := 6) (by decide) (by rw [← r title, h, r])
  refine ⟨ ?_, rows_same ⟩
  subst rows_same
  have t (t : List UInt8) (l : List (List UInt8)) :
      (pagesOf t l).map Page.title = (cut 6 l).map fun _ => t := by
    rw [pagesOf, List.map_map]; rfl
  have h := congrArg (List.map Page.title) h
  rw [t, t] at h
  rcases e : cut 6 rows with _ | ⟨ c, l ⟩
  · exact absurd (no_piece e) some_row
  · rw [e] at h; exact (List.cons.inj h).1

theorem pagesOf_title {title : List UInt8} {rows : List (List UInt8)} :
    ∀ page ∈ pagesOf title rows, page.title = title := by
  intro page mem
  obtain ⟨ _, -, rfl ⟩ := List.mem_map.mp mem
  rfl

theorem pagesOf_ne_nil {title : List UInt8} {rows : List (List UInt8)} (h : rows ≠ []) :
    pagesOf title rows ≠ [] := by
  intro e
  exact h (no_piece (List.map_eq_nil_iff.mp e))

/-- The title of a page of output `number`. -/
def Numbered (number : Nat) (title : List UInt8) : Prop :=
  ∃ rest, title = ascii "Output " ++ decimal number ++ ascii " of " ++ rest

theorem of_space {x : UInt8} {rest : List UInt8} (h : x ∈ (ascii " of " ++ rest).head?) :
    ¬ isDigit x := by
  have e : ascii " of " = [32, 111, 102, 32] := rfl
  rw [e] at h
  simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at h
  subst h; simp [isDigit]

theorem numbered_same {n n' : Nat} {title : List UInt8} (h : Numbered n title)
    (h' : Numbered n' title) : n = n' := by
  obtain ⟨ r, rfl ⟩ := h
  obtain ⟨ r', h' ⟩ := h'
  simp only [List.append_assoc] at h'
  exact (decimal_then (List.append_cancel_left h') (fun x => of_space) (fun x => of_space)).1

theorem outputTitle_injective {n n' c c' : Nat} {d d' : Destination}
    (h : outputTitle n c d = outputTitle n' c' d') : n = n' ∧ c = c' ∧ d.word = d'.word := by
  simp only [outputTitle, List.append_assoc] at h
  obtain ⟨ h1, h ⟩ := decimal_then (List.append_cancel_left h) (fun x => of_space) (fun x => of_space)
  have colon : ascii ": " = [58, 32] := rfl
  obtain ⟨ h2, h ⟩ := decimal_then (List.append_cancel_left h) (by simp [colon, isDigit])
    (by simp [colon, isDigit])
  exact ⟨ h1, h2, List.append_cancel_left h ⟩

/-- The pages of the outputs from number `n + 1` on. -/
def outputsFrom (count n : Nat) (outputs : List (Nat × Destination)) : List Page :=
  (outputs.zipIdx n).flatMap fun ((amount, destination), i) =>
    pagesOf (outputTitle (i + 1) count destination) (amountText amount :: destination.rows)

theorem title_numbered (n count : Nat) (d : Destination) : Numbered n (outputTitle n count d) :=
  ⟨ decimal count ++ (ascii ": " ++ d.word), by simp only [outputTitle, List.append_assoc] ⟩

theorem first_page (count n : Nat) (o : Nat × Destination) (os : List (Nat × Destination))
    (rest : List Page) : ∃ page ∈ (outputsFrom count n (o :: os) ++ rest).head?,
      Numbered (n + 1) page.title := by
  obtain ⟨ first, more, e ⟩ := List.exists_cons_of_ne_nil (pagesOf_ne_nil
    (title := outputTitle (n + 1) count o.2) (rows := amountText o.1 :: o.2.rows) (by simp))
  refine ⟨ first, by simp [outputsFrom, e], ?_ ⟩
  rw [pagesOf_title first (by rw [e]; exact List.mem_cons_self)]
  exact title_numbered _ _ _

theorem not_numbered_next {count n : Nat} {outputs : List (Nat × Destination)} {rest : List Page}
    (hrest : ∀ page ∈ rest.head?, ∀ k, ¬ Numbered k page.title) :
    ∀ page ∈ (outputsFrom count (n + 1) outputs ++ rest).head?, ¬ Numbered (n + 1) page.title := by
  rcases outputs with _ | ⟨ o, outputs ⟩
  · simpa [outputsFrom] using fun page mem => hrest page mem (n + 1)
  · intro page mem numbered
    obtain ⟨ first, mem', next ⟩ := first_page count (n + 1) o outputs rest
    obtain rfl := Option.mem_unique mem mem'
    exact absurd (numbered_same numbered next) (by omega)

theorem outputsFrom_injective {count count' n : Nat} {os os' : List (Nat × Destination)}
    {rest rest' : List Page} (plain : ∀ o ∈ os, Destination.Plain o.2)
    (plain' : ∀ o ∈ os', Destination.Plain o.2)
    (hrest : ∀ page ∈ rest.head?, ∀ k, ¬ Numbered k page.title)
    (hrest' : ∀ page ∈ rest'.head?, ∀ k, ¬ Numbered k page.title)
    (h : outputsFrom count n os ++ rest = outputsFrom count' n os' ++ rest') :
    os = os' ∧ rest = rest' := by
  induction os generalizing os' n with
  | nil =>
    cases os' with
    | nil => exact ⟨ rfl, h ⟩
    | cons o' os' =>
      obtain ⟨ page, mem, numbered ⟩ := first_page count' n o' os' rest'
      rw [← h] at mem
      exact absurd numbered (hrest page mem _)
  | cons o os ih =>
    cases os' with
    | nil =>
      obtain ⟨ page, mem, numbered ⟩ := first_page count n o os rest
      rw [h] at mem
      exact absurd numbered (hrest' page mem _)
    | cons o' os' =>
      have unfolded (count : Nat) (o : Nat × Destination) (os : List (Nat × Destination)) :
          outputsFrom count n (o :: os) =
            pagesOf (outputTitle (n + 1) count o.2) (amountText o.1 :: o.2.rows) ++
              outputsFrom count (n + 1) os := by simp [outputsFrom]
      have titles (count : Nat) (o : Nat × Destination) : ∀ page ∈
          pagesOf (outputTitle (n + 1) count o.2) (amountText o.1 :: o.2.rows),
          Numbered (n + 1) page.title := by
        intro page mem
        rw [pagesOf_title page mem]
        exact title_numbered _ _ _
      rw [unfolded, unfolded, List.append_assoc, List.append_assoc] at h
      obtain ⟨ h1, h2 ⟩ := split_apart (fun page : Page => Numbered (n + 1) page.title) h
        (titles count o) (titles count' o') (not_numbered_next hrest) (not_numbered_next hrest')
      obtain ⟨ title, rows ⟩ := pagesOf_injective (by simp) h1
      obtain ⟨ amount, rows ⟩ := List.cons.inj rows
      obtain ⟨ rfl, rest_same ⟩ := ih (fun o m => plain o (List.mem_cons_of_mem _ m))
        (fun o m => plain' o (List.mem_cons_of_mem _ m)) h2
      have same : o = o' := Prod.ext (amountText_injective amount)
        (destination_injective (plain o List.mem_cons_self) (plain' o' List.mem_cons_self)
          (outputTitle_injective title).2.2 rows)
      exact ⟨ by rw [same], rest_same ⟩

theorem sums_injective {told told' : Told} {rest rest' : List Page}
    (h : told.sums ++ rest = told'.sums ++ rest') :
    told.others = told'.others ∧ told.ourselves = told'.ourselves ∧ told.fee = told'.fee := by
  have one (told : Told) : told.sums = [{ title := ascii "Totals", rows := [ascii "To others",
      amountText told.others, ascii "To you besides change", amountText told.ourselves, ascii "Fee",
      amountText told.fee] }] := by
    simp [Told.sums, pagesOf, cut]
  rw [one, one] at h
  simp only [List.cons_append, List.cons.injEq, Page.mk.injEq, true_and, and_true] at h
  exact ⟨ amountText_injective h.1.1, amountText_injective h.1.2.1, amountText_injective h.1.2.2 ⟩

theorem height_injective {n m : Nat} (h : heightPages n = heightPages m) : n = m := by
  unfold heightPages at h
  split_ifs at h
  · simp_all
  · exact absurd h.symm (pagesOf_ne_nil (by simp [heightRows]))
  · exact absurd h (pagesOf_ne_nil (by simp [heightRows]))
  · have rows := (pagesOf_injective (by simp [heightRows]) h).2
    simp [heightRows] at rows
    exact decimal_injective rows

theorem delay_injective {n m : Nat} (h : delayPages n = delayPages m) : n = m := by
  unfold delayPages at h
  split_ifs at h
  · simp_all
  · exact absurd h.symm (pagesOf_ne_nil (by simp [delayRows]))
  · exact absurd h (pagesOf_ne_nil (by simp [delayRows]))
  · have rows := (pagesOf_injective (by simp [delayRows]) h).2
    simp [delayRows] at rows
    exact decimal_injective rows

theorem height_title (n : Nat) : ∀ page ∈ heightPages n, page.title = ascii "Block height" := by
  unfold heightPages
  split
  · simp
  · exact pagesOf_title

theorem delay_title (n : Nat) : ∀ page ∈ (delayPages n).head?, ¬ page.title = ascii "Block height" := by
  intro page mem
  have mem := List.mem_of_mem_head? mem
  unfold delayPages at mem
  split at mem
  · simp at mem
  · rw [pagesOf_title page mem]; decide

/-- The two pages about waiting have different titles, so none can stand for the other. -/
theorem waits_injective {n m d e : Nat}
    (h : heightPages n ++ delayPages d = heightPages m ++ delayPages e) : n = m ∧ d = e := by
  obtain ⟨ h1, h2 ⟩ := split_apart (fun page : Page => page.title = ascii "Block height") h
    (height_title n) (height_title m) (delay_title d) (delay_title e)
  exact ⟨ height_injective h1, delay_injective h2 ⟩

/-- Whoever has read the pages knows what they tell. -/
theorem pages_injective {told told' : Told} (plain : ∀ o ∈ told.outputs, Destination.Plain o.2)
    (plain' : ∀ o ∈ told'.outputs, Destination.Plain o.2) (h : told.pages = told'.pages) :
    told = told' := by
  have is (told : Told) : told.pages = outputsFrom told.outputs.length 0 told.outputs ++
      (told.sums ++ (told.warnings ++
        ((heightPages told.lockHeight ++ delayPages told.delay) ++ question))) := by
    simp only [Told.pages, List.append_assoc]; rfl
  have not_output (told : Told) (rest : List Page) : ∀ page ∈ (told.sums ++ rest).head?,
      ∀ k, ¬ Numbered k page.title := by
    intro page mem k ⟨ r, e ⟩
    have first : ascii "Totals" = page.title := by
      simp only [Told.sums, pagesOf, cut, List.length_cons, List.length_nil] at mem
      simp only [List.range_succ_eq_map, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv,
        List.map_cons, List.cons_append, List.head?_cons, Option.mem_some_iff] at mem
      rw [← mem]
    rw [← first] at e
    have t : ascii "Totals" = [84, 111, 116, 97, 108, 115] := rfl
    have o : ascii "Output " = [79, 117, 116, 112, 117, 116, 32] := rfl
    simp [t, o] at e
  rw [is, is] at h
  obtain ⟨ outputs, h ⟩ := outputsFrom_injective plain plain' (not_output told _)
    (not_output told' _) h
  obtain ⟨ others, ourselves, fee ⟩ := sums_injective h
  have sums : told.sums = told'.sums := by simp [Told.sums, others, ourselves, fee]
  have warnings : told.warnings = told'.warnings := by
    cases told; cases told'
    simp only at outputs others ourselves fee
    subst_vars
    rfl
  rw [sums, warnings] at h
  have ⟨ lock, delay ⟩ := waits_injective (List.append_cancel_right
    (List.append_cancel_left (List.append_cancel_left h)))
  cases told; cases told'
  simp_all

end Proofs.Pages
