
import OxivaultSigner.Proofs.DescriptorGrammar

/-! # The bounded list of shared signers -/

open Aeneas Aeneas.Std Result core_rs
open core.result.Result (Ok Err)
open Meaning Meaning.Shared Spec.Shared

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}

abbrev Signers := Array descriptor.DescriptorSigner 5#usize

def joined (tokens : List (List UInt8)) := tokens.flatMap (44 :: ·)
def points (ss : List Signer) := ss.map (·.key.point)

private theorem zero_tweak (p : List UInt8) :
    (Spec.Secp256k1.tweakPublic p 0).isNone = (Spec.Secp256k1.decompress p).isNone := by
  have finite : Spec.Secp256k1.decompress p ≠ some .infinity := by
    cases p with
    | nil => simp [Spec.Secp256k1.decompress]
    | cons b l =>
      unfold Spec.Secp256k1.decompress
      split <;> simp
  unfold Spec.Secp256k1.tweakPublic
  rw [ite_eq_right (by decide : ¬ Spec.Secp256k1.n ≤ 0)]
  cases h : Spec.Secp256k1.decompress p with
  | none => rfl
  | some q =>
    cases q with
    | infinity => contradiction
    | affine x y =>
      simp [Spec.Secp256k1.mul, Spec.Secp256k1.add, Spec.Secp256k1.Point.compressed]

private theorem point_check (laws : CurveLaws inst c) (p : Array U8 33#usize) :
    inst.tweak_public c p (Array.repeat 32#usize 0#u8) ⦃ r =>
      r.isNone = (Spec.Secp256k1.decompress (bytes p.val)).isNone ⦄ := by
  apply WP.spec_mono (laws.tweak_public p _)
  intro r result
  rw [← zero_tweak, ← show number (Array.repeat 32#usize 0#u8) = 0 by decide +kernel, ← result]
  simp

private theorem next_signer (t : Slice U8) (i : Usize) (_le : i.val ≤ t.val.length) :
    descriptor.next_signer t i ⦃ r => match r with
    | Ok (some (key,j)) => ∃ token s, Entry token s ∧ Stored t key s ∧
        (bytes t.val).drop i.val = 44 :: (token ++ (bytes t.val).drop j.val) ∧
        j.val ≤ t.val.length
    | _ => True ⦄ := by
  unfold descriptor.next_signer
  step with look t i as ⟨b, hb, bound⟩
  split
  swap
  · simp
  rename_i eq
  have lt := bound (by rw [eq]; decide)
  step as ⟨k, hk⟩
  step with read_signer_sound t k (by omega) as ⟨r, result⟩
  rcases r with ⟨key,j⟩ | e
  swap
  · question_mark
  question_mark
  obtain ⟨token, s, valid, stored, _, _, inside, body⟩ := result
  refine ⟨token, s, valid, stored, ?_, inside⟩
  rw [hk] at body
  rw [List.drop_eq_getElem_cons (by rw [bytes_length]; exact lt)] at hb ⊢
  rw [body]
  rw [eq] at hb
  exact congrArg (· :: _) hb.symm

structure PrefixKeys (t : Slice U8) (a : Signers) (count : Usize) (ss : List Signer) : Prop where
  small : count.val ≤ 5
  length : count.val = ss.length
  stored : List.Forall₂ (Stored t) (a.val.take count.val) ss
  unique : (points ss).Nodup

theorem PrefixKeys.pointsEq {t : Slice U8} {a : Signers} {count : Usize} {ss : List Signer}
    (h : PrefixKeys t a count ss) :
    (a.val.take count.val).map (fun k => bytes k.key.point.val) = points ss := by
  have stored := h.stored
  clear h
  unfold points
  generalize a.val.take count.val = ks at stored ⊢
  induction stored with
  | nil => rfl
  | cons item _ ih => simp only [List.map_cons, item.point, ih]

private theorem extend_keys {t : Slice U8} {a : Signers} {count : Usize} {ss : List Signer}
    (h : PrefixKeys t a count ss) (lt : count.val < 5)
    {key : descriptor.DescriptorSigner} {s : Signer} (item : Stored t key s)
    (fresh : s.key.point ∉ points ss)
    (a' : Signers) (count' : Usize) (updated : a' = a.set count key)
    (next : count'.val = count.val + 1) : PrefixKeys t a' count' (ss ++ [s]) := by
  refine ⟨by omega, by rw [next, h.length, List.length_append]; simp, ?_, ?_⟩
  · rw [next, updated, Array.set_val_eq, take_set_succ _ _ _ (by simpa using lt)]
    have stored := h.stored
    clear h fresh
    generalize a.val.take count.val = ks at stored ⊢
    induction stored with
    | nil => exact .cons item .nil
    | cons head _ ih => exact .cons head ih
  · simp [points, List.nodup_append, show (ss.map (·.key.point)).Nodup from h.unique]
    exact fun a mem eq => fresh (List.mem_map.mpr ⟨a, mem, eq⟩)


private theorem list_loop (laws : CurveLaws inst c) (t : Slice U8) (i : Usize)
    (a : Signers) (count : Usize) (ss : List Signer) (h : PrefixKeys t a count ss)
    (le : i.val ≤ t.val.length) :
    descriptor.read_list_loop inst c t i a count ⦃ r => match r with
    | Ok (a', total, j) => ∃ (tokens : List (List UInt8)) (extra : List Signer),
        tokens.mapM parseSigner = some extra ∧ PrefixKeys t a' total (ss ++ extra) ∧
        (bytes t.val).drop i.val = joined tokens ++ (bytes t.val).drop j.val ∧ j.val ≤ t.val.length
    | Err _ => True ⦄ := by
  unfold descriptor.read_list_loop
  step with next_signer t i le as ⟨r, result⟩
  rcases r with (_ | ⟨key,j⟩) | e
  · question_mark; exact ⟨[], [], rfl, by simpa using h, rfl, le⟩
  swap
  · question_mark
  question_mark
  obtain ⟨token, s, valid, item, body, inside⟩ := result
  split
  · simp
  rename_i ne
  have lt : count.val < 5 := Nat.lt_of_le_of_ne h.small (fun eq => ne (UScalar.eq_of_val_eq (by simpa [descriptor.MAX_SIGNERS] using eq)))
  step with point_check laws key.key.point as ⟨o, point⟩
  rw [item.point] at point
  split
  · simp
  rename_i notNone
  have finite : ∃ q, Spec.Secp256k1.decompress s.key.point = some q := by
    cases eq : Spec.Secp256k1.decompress s.key.point with
    | none => rw [eq] at point; exact False.elim (notNone point)
    | some q => exact ⟨_, rfl⟩
  step as ⟨sl, hs⟩
  step with distinct_from_spec sl key.key.point as ⟨r, distinct⟩
  rcases r with u | e
  swap
  · question_mark
  question_mark
  have fresh : s.key.point ∉ points ss := by
    rw [← h.pointsEq, ← item.point]
    intro mem
    obtain ⟨k, member, eq⟩ := List.mem_map.mp mem
    exact distinct k (by simpa [hs, List.slice, Array.val_to_slice] using member) eq
  step as ⟨a', updated⟩
  step as ⟨next, hn⟩
  have extended := extend_keys h lt item fresh a' next updated hn
  apply WP.spec_mono (list_loop laws t j a' next (ss ++ [s]) extended inside)
  rintro (⟨out, total, k⟩ | e) res
  swap
  · trivial
  obtain ⟨tokens, extra, parsed, saved, suffixEq, size⟩ := res
  refine ⟨token :: tokens, s :: extra, by simp [List.mapM_cons, entry_parsed valid finite, parsed],
    by simpa using saved, ?_, size⟩
  rw [body, suffixEq]
  simp [joined, List.append_assoc]
termination_by 5 - count.val
decreasing_by simp_all; omega



private theorem loop_complete (laws : CurveLaws inst c) (t : Slice U8) (i : Usize)
    (a : Signers) (count : Usize) (ss : List Signer) (h : PrefixKeys t a count ss)
    (tokens : List (List UInt8)) (extra : List Signer)
    (parsed : tokens.mapM parseSigner = some extra)
    (input : (bytes t.val).drop i.val = joined tokens ++ [41,41])
    (few : count.val + extra.length ≤ 5)
    (unique : (points (ss ++ extra)).Nodup) :
    descriptor.read_list_loop inst c t i a count ⦃ r =>
      ∃ a' total j, r = Ok (a', total, j) ∧ total.val = count.val + extra.length ∧
        (bytes t.val).drop j.val = [41,41] ⦄ := by
  induction tokens generalizing i a count ss extra with
  | nil =>
    simp at parsed
    subst extra
    unfold descriptor.read_list_loop descriptor.next_signer
    step with look t i as ⟨b, hb, _⟩
    rw [input] at hb
    have eq : b = 41#u8 := byte_injective hb
    simp only [eq, show 41#u8 ≠ 44#u8 by decide, ite_false, Std.bind_ok]
    question_mark
    exact ⟨a, count, i, rfl, rfl, input⟩
  | cons token tokens ih =>
    rw [List.mapM_cons] at parsed
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
    obtain ⟨s, head, tail, ps, eq⟩ := parsed
    cases eq
    simp only [List.length_cons] at few
    have lt : count.val < 5 := by omega
    have fresh : s.key.point ∉ points ss := by
      simp only [points, List.map_append, List.map_cons, List.nodup_append] at unique
      exact fun mem => unique.2.2 _ mem _ (by simp) rfl
    have form : joined (token :: tokens) = 44 :: (token ++ joined tokens) := rfl
    rw [form, List.cons_append, List.append_assoc] at input
    unfold descriptor.read_list_loop descriptor.next_signer
    step with look t i as ⟨b, hb, bound⟩
    rw [input] at hb
    have eq : b = 44#u8 := byte_injective hb
    have more := bound (by rw [eq]; decide)
    simp only [eq, ite_true]
    step as ⟨k, hk⟩
    have start : (bytes t.val).drop k.val = token ++ (joined tokens ++ [41,41]) := by
      rw [hk, ← List.drop_drop, input]; rfl
    obtain ⟨r, read, key, j, rfl, item, pos⟩ :=
      comes_back (read_signer_complete t k _ _ _ (parsed_entry head) start)
    have ne : count ≠ descriptor.MAX_SIGNERS := fun he => by
      rw [he] at lt; simp [descriptor.MAX_SIGNERS] at lt
    simp only [read, Std.bind_ok, branch_ok, ne, ite_false]
    step with point_check laws key.key.point as ⟨o, point⟩
    obtain ⟨q, valid⟩ := (parse_signer_valid head).2
    rw [item.point, valid] at point
    split
    · rename_i none
      change o.isNone = true at none
      rw [none] at point
      contradiction
    step as ⟨sl, hs⟩
    step with distinct_from_spec sl key.key.point as ⟨r, distinct⟩
    rcases r with u | e
    swap
    · obtain ⟨k', mem, pk⟩ := distinct
      exfalso
      apply fresh
      rw [← h.pointsEq, ← item.point]
      exact List.mem_map.mpr ⟨k', by simpa [hs, List.slice, Array.val_to_slice] using mem, pk⟩
    question_mark
    step as ⟨a', updated⟩
    step as ⟨next, hn⟩
    have extended := extend_keys h lt item fresh a' next updated hn
    have after : (bytes t.val).drop j.val = joined tokens ++ [41,41] := by
      rw [pos, ← List.drop_drop, start, List.drop_left]
    apply WP.spec_mono (ih j a' next _ extended tail ps after (by omega) (by simpa using unique))
    rintro _ ⟨out, total, z, rfl, num, endPos⟩
    exact ⟨out, total, z, rfl, by rw [List.length_cons]; omega, endPos⟩

private theorem empty (t : Slice U8) (a : Signers) : PrefixKeys t a 0#usize [] :=
  ⟨by simp, rfl, by simp, by simp [points]⟩

theorem list_sound (laws : CurveLaws inst c) (t : Slice U8) (i : Usize) (le : i.val ≤ t.val.length) :
    descriptor.read_list inst c t i ⦃ r => match r with
    | Ok (a, count, j) => ∃ (tokens : List (List UInt8)) (ss : List Signer),
        tokens.mapM parseSigner = some ss ∧ PrefixKeys t a count ss ∧
        (bytes t.val).drop i.val = joined tokens ++ (bytes t.val).drop j.val ∧ j.val ≤ t.val.length
    | Err _ => True ⦄ := by
  unfold descriptor.read_list
  simpa using list_loop laws t i (Array.repeat 5#usize descriptor.EMPTY_SIGNER) 0#usize [] (empty t _) le

theorem list_complete (laws : CurveLaws inst c) (t : Slice U8) (i : Usize)
    (tokens : List (List UInt8)) (ss : List Signer) (parsed : tokens.mapM parseSigner = some ss)
    (input : (bytes t.val).drop i.val = joined tokens ++ [41,41])
    (few : ss.length ≤ 5) (unique : (points ss).Nodup) :
    descriptor.read_list inst c t i ⦃ r =>
      ∃ a count j, r = Ok (a, count, j) ∧ count.val = ss.length ∧
        (bytes t.val).drop j.val = [41,41] ⦄ := by
  unfold descriptor.read_list
  simpa using loop_complete laws t i (Array.repeat 5#usize descriptor.EMPTY_SIGNER) 0#usize []
    (empty t _) tokens ss parsed input (by simpa using few) unique


private theorem get_stored {t : Slice U8} {keys : List descriptor.DescriptorSigner} {ss : List Signer}
    (stored : List.Forall₂ (Stored t) keys ss) (i : Nat) (s : Signer) (named : ss[i]? = some s) :
    ∃ k, keys[i]? = some k ∧ Stored t k s := by
  induction stored generalizing i with
  | nil => simp at named
  | cons item rest ih =>
    cases i with
    | zero => cases Option.some.inj named; exact ⟨_, rfl, item⟩
    | succ i => exact ih i named

theorem represents_list (d : descriptor.Descriptor) (w : Wallet) (valid : w.ValidList)
    (required : d.required.val = w.required) (h : PrefixKeys d.text d.signers d.count w.signers) :
    Represents d w := by
  refine ⟨required, h.length, valid, ?_⟩
  intro i s named
  have lt := (List.getElem?_eq_some_iff.mp named).choose
  rw [← h.length] at lt
  obtain ⟨k, index, item⟩ := get_stored h.stored _ _ named
  rw [List.getElem?_take_of_lt lt] at index
  obtain ⟨origin, pub, result⟩ := stored_display d i s k item lt h.small index
  exact ⟨k, origin, pub, index, item.fp, item.point, item.chain, result⟩

end Proofs.Shared