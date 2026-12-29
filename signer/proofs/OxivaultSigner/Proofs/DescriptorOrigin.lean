
import OxivaultSigner.Proofs.DescriptorNumber
import OxivaultSigner.Meaning.Shared

/-! # Reading origin components and the account number on an accepted origin -/

open Aeneas Aeneas.Std Result core_rs
open core.result.Result (Ok Err)
open Spec.Shared Meaning Meaning.Shared

namespace Proofs.Shared

private theorem decimal_valid {ds : List UInt8} {n : Nat} (h : decimal ds = some n) :
    (∀ b ∈ ds, decimalDigit b = true) ∧ n < 2^31 := by
  unfold decimal at h
  split at h
  · contradiction
  rename_i ne
  clear ne
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨digits, parsed, last⟩ := h
  constructor
  · clear last
    induction ds generalizing digits with
    | nil => simp
    | cons b ds ih =>
      rw [List.mapM_cons] at parsed
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
      obtain ⟨x, eq, xs, tail, _⟩ := parsed
      split at eq
      · rename_i pass
        exact List.forall_mem_cons.mpr ⟨decide_eq_true pass, ih xs tail⟩
      · contradiction
  · split at last
    · cases last; assumption
    · contradiction

private def suffix : Option UInt8 → List UInt8
  | none => []
  | some b => [b]

private theorem path_form {part : List UInt8} {n : Nat} (h : pathStep part = some n) :
    ∃ ds m mark, decimal ds = some m ∧ part = ds ++ suffix mark ∧
      (mark = none ∧ n = m ∨ (mark = some 104 ∨ mark = some 39) ∧ n = m + 2^31) := by
  unfold pathStep at h
  cases eq : part.reverse with
  | nil => simp [eq] at h
  | cons b l =>
    rw [eq] at h
    simp only at h
    split at h
    · rename_i valid
      obtain ⟨m, parsed, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨l.reverse, m, some b, parsed, by simpa [suffix] using
        (congrArg List.reverse eq), Or.inr ⟨by simpa using valid, rfl⟩⟩
    · exact ⟨part, n, none, h, by simp [suffix], Or.inl ⟨rfl, rfl⟩⟩

private theorem look (text : Slice U8) (i : Usize) :
    descriptor.at text i ⦃ b =>
      byte b = ((bytes text.val).drop i.val).headD 0 ∧ (b ≠ 0#u8 → i.val < text.val.length) ⦄ := by
  unfold descriptor.at
  dsimp only
  split
  · rename_i past
    have ge : (bytes text.val).length ≤ i.val := by rw [bytes_length]; exact past
    rw [List.drop_eq_nil_of_le ge]
    simp [byte]
  · rename_i lt
    have inside : i.val < text.val.length := Nat.lt_of_not_ge lt
    step as ⟨b, hb⟩
    rw [bytes, ← List.map_drop, List.drop_eq_getElem_cons inside, ← hb]
    exact ⟨rfl, fun _ => inside⟩

def Delimited (rest : List UInt8) : Prop :=
  rest.headD 0 = 0 ∨ rest.headD 0 = 47 ∨ rest.headD 0 = 93

theorem origin_number_valid (text : Slice U8) (start : Usize) (part rest : List UInt8) (n : Nat)
    (input : (bytes text.val).drop start.val = part ++ rest)
    (parsed : pathStep part = some n) (endPart : Delimited rest) :
    descriptor.origin_number text start ⦃ r => ∃ x j, r = Ok (x,j) ∧
      x.val = n ∧ j.val = start.val + part.length ⦄ := by
  obtain ⟨ds, m, mark, dec, rfl, form⟩ := path_form parsed
  have valid := decimal_valid dec
  have done : (suffix mark ++ rest).takeWhile decimalDigit = [] := by
    rcases form with ⟨rfl, _⟩ | ⟨(rfl | rfl), _⟩
    · cases rest with
      | nil => rfl
      | cons b l =>
        change b = 0 ∨ b = 47 ∨ b = 93 at endPart
        rcases endPart with (rfl | rfl | rfl) <;> rfl
    · rfl
    · rfl
  have digitsEq : ((bytes text.val).drop start.val).takeWhile decimalDigit = ds := by
    rw [input, List.append_assoc, List.takeWhile_append_of_pos valid.1, done, List.append_nil]
  unfold descriptor.origin_number
  step with number_spec text start as ⟨r, number⟩
  rw [digitsEq, dec] at number
  rcases r with ⟨x, j⟩ | e
  swap
  · contradiction
  question_mark
  obtain ⟨eq, pos, small, _⟩ := number
  obtain rfl := Option.some.inj eq
  step with look text j as ⟨b, hb, room⟩
  rw [pos, ← List.drop_drop, input, List.append_assoc, List.drop_left] at hb
  rcases form with ⟨rfl, rfl⟩ | ⟨(rfl | rfl), rfl⟩
  · have ne1 : b ≠ 104#u8 := by
      intro h
      rw [h] at hb
      change 104 = rest.headD (0 : UInt8) at hb
      unfold Delimited at endPart
      rw [← hb] at endPart
      revert endPart; decide
    have ne2 : b ≠ 39#u8 := by
      intro h
      rw [h] at hb
      change 39 = rest.headD (0 : UInt8) at hb
      unfold Delimited at endPart
      rw [← hb] at endPart
      revert endPart; decide
    simp [ne1, ne2, suffix, pos]
  · have same : b = 104#u8 := byte_injective (show byte b = byte 104#u8 from hb)
    have inside := room (by rw [same]; decide)
    simp only [same, ite_true, derive.HARDENED]
    step as ⟨y, hy⟩
    step as ⟨k, hk⟩
    exact ⟨y, k, rfl, hy, by simp [hk, pos, suffix, Nat.add_assoc]⟩
  · have same : b = 39#u8 := byte_injective (show byte b = byte 39#u8 from hb)
    have inside := room (by rw [same]; decide)
    simp only [same, show 39#u8 ≠ 104#u8 by decide, ite_false, ite_true, derive.HARDENED]
    step as ⟨y, hy⟩
    step as ⟨k, hk⟩
    exact ⟨y, k, rfl, hy, by simp [hk, pos, suffix, Nat.add_assoc]⟩


private def Remaining (text : Slice U8) (i : Usize) (path : List Nat) : Prop :=
  i.val ≤ text.val.length ∧ ∃ parts : List (List UInt8), parts.mapM pathStep = some path ∧
    (bytes text.val).drop i.val = parts.flatMap (47 :: ·)

private theorem grouped (parts : List (List UInt8)) (h : parts ≠ []) :
    parts.flatMap (47 :: ·) = 47 :: List.intercalate [47] parts := by
  induction parts with
  | nil => contradiction
  | cons a parts ih =>
    cases parts with
    | nil => simp [List.intercalate]
    | cons b tl =>
      rw [List.flatMap_cons, ih (by simp)]
      simp [List.intercalate, List.intersperse]

private theorem remaining (origin : Slice U8) (len : 8 ≤ origin.val.length) (path : List Nat)
    (h : PathText ((bytes origin.val).drop 8) path) : Remaining origin 8#usize path := by
  refine ⟨len, ?_⟩
  rcases h with ⟨nil, rfl⟩ | ⟨hd, ps⟩
  · exact ⟨[], rfl, nil⟩
  let l := (bytes origin.val).drop 8
  change l.head? = some 47 at hd
  change ((l.drop 1).splitOn 47).mapM pathStep = some path at ps
  refine ⟨_, ps, ?_⟩
  have nonempty : (l.drop 1).splitOn 47 ≠ [] := by
    intro eq
    have h := List.intercalate_splitOn (xs := l.drop 1) 47
    rw [eq] at h
    have : l.drop 1 = [] := h.symm
    simp [this, List.splitOn] at eq
  change l = _
  rw [grouped _ nonempty, List.intercalate_splitOn]
  generalize l = xs at hd ⊢
  cases xs <;> simp_all

private theorem component (text : Slice U8) (i : Usize) (path : List Nat)
    (h : Remaining text i path) :
    shared_wallet.component text i ⦃ r => match r with
      | Ok (x,j) => ∃ tail, path = x.val :: tail ∧ Remaining text j tail
      | Err _ => path = [] ⦄ := by
  obtain ⟨le, parts, parsed, eq⟩ := h
  unfold shared_wallet.component
  dsimp only
  cases parts with
  | nil =>
    have empty : i.val = text.val.length := by
      have length := congrArg List.length eq
      simp [bytes_length] at length
      omega
    rw [ite_eq_left (show i ≥ text.len from Nat.le_of_eq empty.symm)]
    simp only [WP.spec_ok]
    exact (Option.some.inj parsed).symm
  | cons part parts =>
    rw [List.mapM_cons] at parsed
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨n, pathPart, rest, pathRest, eqPath⟩ := parsed
    cases eqPath
    rw [List.flatMap_cons, List.cons_append] at eq
    have length := congrArg List.length eq
    simp [bytes_length] at length
    have lt : i.val < text.val.length := by omega
    rw [ite_eq_right (show ¬i ≥ text.len from Nat.not_le_of_gt lt)]
    step as ⟨b, hb⟩
    rw [bytes, ← List.map_drop, List.drop_eq_getElem_cons lt, ← hb, List.map_cons] at eq
    obtain ⟨head, tail⟩ := List.cons.inj eq
    have slash : b = 47#u8 := byte_injective head
    simp only [slash, bne_self_eq_false, Bool.false_eq_true, ite_false]
    step as ⟨j, hj⟩
    have input : (bytes text.val).drop j.val = part ++ parts.flatMap (47 :: ·) := by
      rw [hj, bytes, ← List.map_drop]; exact tail
    have stop : Delimited (parts.flatMap (47 :: ·)) := by
      cases parts <;> simp [Delimited]
    apply WP.spec_mono (origin_number_valid text j part _ n input pathPart stop)
    rintro _ ⟨x, k, rfl, rfl, hk⟩
    refine ⟨rest, rfl, by omega, parts, pathRest, ?_⟩
    rw [hk, ← List.drop_drop, input, List.drop_left]



private theorem at_end {text : Slice U8} {pos : Usize} {path : List Nat} (h : Remaining text pos path) :
    pos.val = text.val.length ↔ path = [] := by
  obtain ⟨le, parts, parsed, eq⟩ := h
  have length := congrArg List.length eq
  cases parts with
  | nil =>
    simp [bytes_length] at length
    simp at parsed
    simp [← parsed]
    omega
  | cons part parts =>
    rw [List.mapM_cons] at parsed
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨n, _, rest, _, eqPath⟩ := parsed
    cases eqPath
    simp [bytes_length] at length
    simp
    omega

/-- On an origin read by the grammar, the account reader recognizes precisely the
four hardened BIP-48 components and consumes the complete path. -/
theorem account_number_spec (origin : Slice U8) (len : 8 ≤ origin.val.length) (path : List Nat)
    (h : PathText ((bytes origin.val).drop 8) path) :
    shared_wallet.account_number origin ⦃ r => match r with
      | Ok a => a.val < 2 ^ 31 ∧ path = accountPath a.val
      | Err _ => ∀ a, a < 2 ^ 31 → path ≠ accountPath a ⦄ := by
  unfold shared_wallet.account_number
  have rem0 := remaining origin len path h
  step with component origin _ _ rem0 as ⟨r, part⟩
  rcases r with ⟨x1, j1⟩ | e
  swap
  · question_mark; simp [part, accountPath]
  question_mark
  obtain ⟨tail1, rfl, rem1⟩ := part
  step with component origin _ _ rem1 as ⟨r, part⟩
  rcases r with ⟨x2, j2⟩ | e
  swap
  · question_mark; simp [part, accountPath]
  question_mark
  obtain ⟨tail2, rfl, rem2⟩ := part
  step with component origin _ _ rem2 as ⟨r, part⟩
  rcases r with ⟨x3, j3⟩ | e
  swap
  · question_mark; simp [part, accountPath]
  question_mark
  obtain ⟨tail3, rfl, rem3⟩ := part
  step with component origin _ _ rem3 as ⟨r, part⟩
  rcases r with ⟨x4, j4⟩ | e
  swap
  · question_mark; simp [part, accountPath]
  question_mark
  obtain ⟨tail4, rfl, rem4⟩ := part
  have last := at_end rem4
  let unexpected : Result (core.result.Result U32 refusal.Refusal) :=
    ok (Err refusal.Refusal.UnexpectedPath)
  conv =>
    lhs
    change (if j4 != origin.len then unexpected else do
      let p ← derive.HARDENED + 48#u32
      if x1 != p then unexpected else
        let net ← derive.HARDENED + 1#u32
        if x2 != net then unexpected else
          if x3 < derive.HARDENED then unexpected else
            let k ← derive.HARDENED + 2#u32
            if x4 != k then unexpected else
              let a ← x3 - derive.HARDENED
              ok (Ok a))
  unfold unexpected
  by_cases ne : (j4 != origin.len) = true
  · erw [ite_eq_left ne]
    have more : tail4 ≠ [] := fun nil => (show j4.val ≠ origin.val.length by simpa using ne) (last.mpr nil)
    simp [accountPath, more]
  have lastEq : j4 = origin.len := UScalar.eq_of_val_eq (by simpa using ne)
  erw [ite_eq_right ne]
  have empty : tail4 = [] := last.mp (congrArg UScalar.val lastEq)
  simp only [derive.HARDENED, accountPath, empty]
  step as ⟨p, hp⟩
  split
  · rename_i ne
    have diff : x1.val ≠ p.val := by simpa using ne
    simp [← hp, diff]
  rename_i purpose
  have purpose : x1 = p := UScalar.eq_of_val_eq (by simpa using purpose)
  step as ⟨net, hn⟩
  split
  · rename_i ne
    have diff : x2.val ≠ net.val := by simpa using ne
    simp [← hn, diff]
  rename_i network
  have network : x2 = net := UScalar.eq_of_val_eq (by simpa using network)
  split
  · rename_i small
    simp only [WP.spec_ok, ne_eq, List.cons.injEq]
    intro a _ eq
    have := eq.2.2.1
    scalar_tac
  step as ⟨script, hs⟩
  split
  · rename_i ne
    have diff : x4.val ≠ script.val := by simpa using ne
    simp [← hs, diff]
  rename_i kind
  have kind : x4 = script := UScalar.eq_of_val_eq (by simpa using kind)
  step as ⟨account, ha⟩
  simp [purpose, hp, network, hn, kind, hs]
  scalar_tac

end Proofs.Shared
