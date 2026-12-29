
import OxivaultSigner.Proofs.DescriptorEntry

/-! # The split fields in a signer and the grammar of a stored entry -/

open Aeneas Aeneas.Std Result core_rs
open Meaning Meaning.Shared Spec.Shared

namespace Proofs.Shared

private theorem successful {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) (x : α) (mem : x ∈ xs) : ∃ y, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, h, ys, rest, _⟩ := h
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_, h⟩
    · exact ih rest later

private theorem finger_clean {fp value : List UInt8} (h : fingerprint fp = some value) :
    fp.length = 8 ∧ 47 ∉ fp ∧ 93 ∉ fp ∧ 44 ∉ fp := by
  unfold fingerprint at h
  split at h
  · contradiction
  rename_i len
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨digits, ok, _⟩ := h
  refine ⟨not_not.mp len, ?_, ?_, ?_⟩ <;> intro mem <;>
    obtain ⟨v, eq⟩ := successful ok _ mem <;>
    change (none : Option Nat) = some v at eq <;> contradiction

private theorem key_clean {pub : List UInt8} {key : ExtendedPublicKey} (h : tpub pub = some key) :
    pub.length = 111 ∧ 93 ∉ pub ∧ 44 ∉ pub := by
  unfold tpub at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, valid, h⟩ := h
  split at h
  · contradiction
  rename_i len
  unfold base58 at valid
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at valid
  obtain ⟨digits, ok, _⟩ := valid
  refine ⟨not_not.mp (not_or.mp len).1, ?_, ?_⟩ <;> intro mem <;>
    obtain ⟨v, eq⟩ := successful ok _ mem <;>
    change (none : Option Nat) = some v at eq <;> contradiction

private theorem path_clean {txt : List UInt8} {path : List Nat} (h : PathText txt path) :
    93 ∉ txt ∧ 44 ∉ txt := by
  rcases h with ⟨rfl, _⟩ | ⟨hd, parts⟩
  · simp
  cases txt with
  | nil => contradiction
  | cons b l =>
    cases Option.some.inj hd
    change (l.splitOn 47).mapM pathStep = some path at parts
    have expand : (47 : UInt8) :: l = (l.splitOn 47).flatMap (47 :: ·) := by
      rw [grouped (l.splitOn 47) (List.splitOnP_ne_nil _ _), List.intercalate_splitOn]
    rw [expand]
    constructor <;> intro mem <;>
      obtain ⟨p, hp, inside⟩ := List.mem_flatMap.mp mem <;>
      obtain ⟨n, step⟩ := successful parts p hp <;>
      simp at inside <;>
      have bad := part_chars step _ inside <;>
      revert bad <;> decide

theorem entry_clean {token : List UInt8} {s : Signer} (h : Entry token s) : 44 ∉ token := by
  obtain ⟨⟨fp, origin, pub, rfl, _, f, p, _, k⟩, _⟩ := h
  have a := (finger_clean f).2.2.2
  have b := (path_clean p).2
  have c := (key_clean k).2.2
  have d : (44 : UInt8) ∉ ascii "/<0;1>/*" := by decide
  simp [a, b, c, d]

theorem entry_parsed {token : List UInt8} {s : Signer} (h : Entry token s)
    (valid : ∃ q, Spec.Secp256k1.decompress s.key.point = some q) :
    parseSigner token = some s := by
  obtain ⟨⟨fp, origin, pub, rfl, _, f, p, plen, k⟩, depth, last, parent⟩ := h
  obtain ⟨q, point⟩ := valid
  obtain ⟨_, slash, close, _⟩ := finger_clean f
  have headClean : (93 : UInt8) ∉ 91 :: (fp ++ origin) := by simp [close, (path_clean p).1]
  have tailClean : (93 : UInt8) ∉ pub ++ ascii "/<0;1>/*" := by
    simp [(key_clean k).2.1, show (93 : UInt8) ∉ ascii "/<0;1>/*" by decide]
  have originEq : ((fp ++ origin).splitOn 47).headD [] = fp := by
    rcases p with ⟨rfl, _⟩ | ⟨hd, _⟩
    · simp [List.splitOn_eq_singleton slash]
    · cases origin with
      | nil => contradiction
      | cons b l => cases Option.some.inj hd; rw [split_separator _ _ slash]; rfl
  have pathEq : (((fp ++ origin).splitOn 47).drop 1).mapM pathStep = some s.path := by
    rcases p with ⟨rfl, empty⟩ | ⟨hd, rest⟩
    · simp [List.splitOn_eq_singleton slash, empty]
    · cases origin with
      | nil => contradiction
      | cons b l => cases Option.some.inj hd; rw [split_separator _ _ slash]; exact rest
  unfold parseSigner
  rw [← List.cons_append, split_separator _ _ headClean, List.splitOn_eq_singleton tailClean]
  have dropped : (pub ++ ascii "/<0;1>/*").drop 111 = ascii "/<0;1>/*" := by rw [← plen, List.drop_left]
  have root : ¬ (s.path.isEmpty ∧ s.key.parent ≠ [0,0,0,0]) := fun h => h.2 (parent h.1)
  simp only [List.head?_cons, ne_eq, not_true_eq_false, dropped, or_self, ite_false,
    List.drop_one, List.tail_cons, originEq, f, Option.bind_eq_bind, Option.bind_some,
    List.take_left' plen, k, depth, last, point, Option.isNone_some, Bool.false_eq_true]
  rw [List.drop_one] at pathEq
  simp only [pathEq, Option.bind_some, not_true_eq_false, root, or_self, ite_false]


theorem parsed_entry {token : List UInt8} {s : Signer} (parsed : parseSigner token = some s) :
    Entry token s := by
  have metaData := (parse_signer_valid parsed).1
  refine ⟨?_, metaData⟩
  unfold parseSigner at parsed
  dsimp only at parsed
  split at parsed
  swap
  · contradiction
  rename_i head tail pieces
  have shape := List.intercalate_splitOn (xs := token) 93
  rw [pieces] at shape
  split at parsed
  · contradiction
  rename_i good
  simp only [not_or, not_not] at good
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨fp, f, path, p, key, k, last⟩ := parsed
  split at last
  · contradiction
  obtain rfl := Option.some.inj last
  obtain ⟨len, _⟩ := finger_clean f
  have plen := (key_clean k).1
  have suffixEq := List.take_append_drop 111 tail
  rw [good.2] at suffixEq
  cases head with
  | nil => contradiction
  | cons b head =>
    cases Option.some.inj good.1
    change fingerprint ((head.splitOn 47).headD []) = some fp at f
    change ((head.splitOn 47).drop 1).mapM pathStep = some path at p
    have origin := List.intercalate_splitOn (xs := head) 47
    have nonempty : (head.splitOn 47) ≠ [] := List.splitOnP_ne_nil _ _
    cases eq : head.splitOn 47 with
    | nil => contradiction
    | cons digits parts =>
      change ((head.splitOn 47).headD []).length = 8 at len
      rw [eq] at origin f p len
      change digits.length = 8 at len
      change parts.mapM pathStep = some path at p
      have join : digits ++ parts.flatMap (47 :: ·) = head := by
        cases parts with
        | nil => simpa [List.intercalate] using origin
        | cons a l =>
          rw [grouped _ (by simp)]
          simpa [List.intercalate, List.intersperse] using origin
      have valid : PathText (parts.flatMap (47 :: ·)) path := by
        cases parts with
        | nil => left; exact ⟨rfl, (Option.some.inj p).symm⟩
        | cons a parts =>
          rw [← join, List.flatMap_cons, List.cons_append,
            split_separator _ _ (show 47 ∉ digits from (finger_clean f).2.1)] at eq
          have he := (List.cons.inj eq).2
          refine .inr ⟨rfl, ?_⟩
          rw [List.flatMap_cons, List.cons_append, List.drop_one, List.tail_cons, he]
          exact p
      refine ⟨digits, parts.flatMap (47 :: ·), tail.take 111, ?_, len, f, valid, plen, k⟩
      rw [suffixEq, ← shape, join]
      simp [List.intercalate, List.intersperse]


end Proofs.Shared
