
import OxivaultSigner.Proofs.DescriptorOrigin
import OxivaultSigner.Proofs.DescriptorFingerprint
import OxivaultSigner.Proofs.DescriptorBase58

/-! # One descriptor entry and its displayed text -/

open Aeneas Aeneas.Std Result core_rs
open core.result.Result (Ok Err)
open Meaning Meaning.Shared Spec.Shared

namespace Proofs.Shared

theorem expect_spec (text : Slice U8) (i : Usize) (p : Slice U8)
    (le : i.val ≤ text.val.length) :
    descriptor.expect text i p ⦃ r => match r with
    | Ok j => j.val = i.val + p.val.length ∧ j.val ≤ text.val.length ∧
        (bytes text.val).drop i.val = bytes p.val ++ (bytes text.val).drop j.val
    | Err _ => ∀ rest, (bytes text.val).drop i.val ≠ bytes p.val ++ rest ⦄ := by
  unfold descriptor.expect
  dsimp only
  rw [ite_eq_right (show ¬i > text.len from Nat.not_lt.mpr le)]
  step as ⟨n, hn⟩
  split
  · rename_i big
    simp only [WP.spec_ok]
    intro rest eq
    have := congrArg List.length eq
    simp only [List.length_drop, List.length_append, bytes_length] at this
    scalar_tac
  step as ⟨j, hj⟩
  step as ⟨sl, hs⟩
  have part : bytes sl.val = ((bytes text.val).drop i.val).take p.val.length := by
    simp [hs, List.slice, bytes, hj, List.map_take, List.map_drop]
  step as ⟨b, cmp⟩
  split
  · rename_i ne
    simp only [WP.spec_ok]
    intro rest eq
    apply cmp.mp ne
    rw [part, eq, ← bytes_length, List.take_left]
  rename_i same
  have eq : bytes sl.val = bytes p.val := by
    by_contra ne
    exact same (cmp.mpr ne)
  simp only [WP.spec_ok]
  refine ⟨hj, by scalar_tac, ?_⟩
  rw [← eq, part, show j.val = i.val + p.val.length from hj, ← List.drop_drop, List.take_append_drop]

/-- A single key before the public point check in the list loop. -/
structure Entry (token : List UInt8) (s : Signer) : Prop where
  parts : ∃ (fp path pub : List UInt8),
    token = 91 :: (fp ++ path ++ 93 :: (pub ++ ascii "/<0;1>/*")) ∧
    fp.length = 8 ∧ fingerprint fp = some s.fingerprint ∧ PathText path s.path ∧
    pub.length = 111 ∧ tpub pub = some s.key
  metadata : MatchesOrigin s.path s.key

structure Stored (body : Slice U8) (key : descriptor.DescriptorSigner) (s : Signer) : Prop where
  fp : bytes key.fingerprint.val = s.fingerprint
  point : bytes key.key.point.val = s.key.point
  chain : bytes key.key.chain.val = s.key.chain
  bounds : key.origin_start.val + 8 ≤ key.origin_end.val ∧ key.origin_end.val + 112 ≤ body.val.length
  origin : ∃ fp path : List UInt8, fp.length = 8 ∧ fingerprint fp = some s.fingerprint ∧ PathText path s.path ∧
    ((bytes body.val).drop key.origin_start.val).take (key.origin_end.val - key.origin_start.val) = fp ++ path
  pub : tpub (((bytes body.val).drop (key.origin_end.val + 1)).take 111) = some s.key

private theorem block (t a : Slice U8) (i j : Usize) (n : Nat)
    (h : a.val = List.slice i.val j.val t.val) (pos : j.val = i.val + n)
    (inside : j.val ≤ t.val.length) :
    a.val.length = n ∧ (bytes t.val).drop i.val = bytes a.val ++ (bytes t.val).drop j.val := by
  simp only [h, List.slice, pos, Nat.add_sub_cancel_left]
  constructor
  · rw [List.length_take, List.length_drop]; omega
  · unfold bytes
    rw [List.map_take, List.map_drop, ← List.drop_drop, List.take_append_drop]


private theorem bracket (t : Slice U8) (j : Usize) (hb : ((bytes t.val).drop j.val).headD 0 = 93)
    (lt : j.val < t.val.length) :
    (bytes t.val).drop j.val = 93 :: (bytes t.val).drop (j.val + 1) := by
  rw [List.drop_eq_getElem_cons (by rw [bytes_length]; exact lt)] at hb ⊢
  exact congrArg (· :: _) hb

theorem read_signer_sound (t : Slice U8) (i : Usize) (le : i.val ≤ t.val.length) :
    descriptor.read_signer t i ⦃ r => match r with
    | Ok (key, j) => ∃ token s, Entry token s ∧ Stored t key s ∧
        j.val = i.val + token.length ∧ i.val < j.val ∧ j.val ≤ t.val.length ∧
        (bytes t.val).drop i.val = token ++ (bytes t.val).drop j.val
    | Err _ => True ⦄ := by
  unfold descriptor.read_signer
  simp only [lift, Std.bind_ok]
  step with expect_spec t i _ le as ⟨r, openPos⟩
  rcases r with start | e
  swap
  · question_mark
  question_mark
  obtain ⟨startPos, inside, opened⟩ := openPos
  change start.val = i.val + 1 at startPos
  change (bytes t.val).drop i.val = 91 :: (bytes t.val).drop start.val at opened
  step as ⟨room, hr⟩
  split
  · simp
  step as ⟨p, hp⟩
  step as ⟨fp, hfp⟩
  have pLe : p.val ≤ t.val.length := by scalar_tac
  obtain ⟨len, fpEq⟩ := block t fp start p 8 hfp hp pLe
  step with fingerprint_spec fp len as ⟨r, finger⟩
  rcases r with f | e
  swap
  · question_mark
  question_mark
  step with read_origin_sound t p pLe as ⟨r, origin⟩
  rcases r with ⟨d, c, j⟩ | e
  swap
  · question_mark
  question_mark
  obtain ⟨written, path, valid, _, depth, last, pos, pathEq, _⟩ := origin
  step with look t j as ⟨b, hb, bound⟩
  split
  · simp
  rename_i close
  have eq : b = 93#u8 := UScalar.eq_of_val_eq (by simpa using close)
  have lt := bound (by rw [eq]; decide)
  have closing := bracket t j (by rw [← hb, eq]; rfl) lt
  step as ⟨k, hk⟩
  step as ⟨free, hf⟩
  split
  · simp
  step as ⟨z, hz⟩
  step as ⟨pub, hpub⟩
  have zLe : z.val ≤ t.val.length := by scalar_tac
  obtain ⟨pubLen, pubEq⟩ := block t pub k z 111 hpub hz zLe
  step with extended_key_spec pub d c pubLen as ⟨r, decoded⟩
  rcases r with stored | e
  swap
  · question_mark
  question_mark
  obtain ⟨key, read, metadata, point, chain⟩ := decoded
  step with expect_spec t z _ zLe as ⟨r, ending⟩
  rcases r with endPos | e
  swap
  · question_mark
  question_mark
  obtain ⟨atEnd, fits, suffixEq⟩ := ending
  change endPos.val = z.val + 8 at atEnd
  change (bytes t.val).drop z.val = ascii "/<0;1>/*" ++ (bytes t.val).drop endPos.val at suffixEq
  let token := 91 :: (bytes fp.val ++ written ++ 93 :: (bytes pub.val ++ ascii "/<0;1>/*"))
  let s : Signer := ⟨bytes f.val, path, key⟩
  have keyOrigin : MatchesOrigin path key := by
    obtain ⟨dk, ck, root⟩ := metadata
    refine ⟨dk.trans depth, ck.trans last, ?_⟩
    intro empty
    exact root (by simp [depth, List.isEmpty_iff.mp empty])
  have fpLen : (bytes fp.val).length = 8 := by rwa [bytes_length]
  have plen : (bytes pub.val).length = 111 := by rwa [bytes_length]
  have size : token.length = 1 + (8 + written.length + (1 + (111 + 8))) := by
    simp only [token, List.length_cons, List.length_append, fpLen, plen,
      show (ascii "/<0;1>/*").length = 8 from rfl]
    omega
  refine ⟨token, s, ⟨⟨_, _, _, rfl, fpLen, finger, valid, plen, read⟩, keyOrigin⟩,
    ⟨rfl, point, chain, ?_, ⟨_, _, fpLen, finger, valid, ?_⟩, ?_⟩, by omega, by omega, fits, ?_⟩
  · change start.val + 8 ≤ j.val ∧ j.val + 112 ≤ t.val.length
    omega
  · change ((bytes t.val).drop start.val).take (j.val - start.val) = _
    rw [fpEq, pathEq, ← List.append_assoc, List.take_left' (by simp [fpLen]; omega)]
  · change tpub (((bytes t.val).drop (j.val + 1)).take 111) = _
    rw [← hk, pubEq, List.take_left' plen]
    exact read
  · rw [opened, fpEq, pathEq, closing, ← hk, pubEq, suffixEq]
    simp [token, List.append_assoc]



private theorem tpub_depth {pub : List UInt8} {key : ExtendedPublicKey} (h : tpub pub = some key) :
    key.depth ≤ 255 := by
  unfold tpub at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨n, _, h⟩ := h
  split at h
  · contradiction
  split at h
  · contradiction
  obtain rfl := Option.some.inj h
  let depth := (((Spec.bigEndian 82 n).take 78).drop 4).take 1
  change Spec.ofBigEndian depth ≤ 255
  have fits := ofBigEndian_lt depth
  have le : depth.length ≤ 1 := by simp [depth]
  have small := Nat.pow_le_pow_right (n := 256) (by decide) le
  omega

private theorem block_exact (t a : Slice U8) (i j : Usize) (n : Nat)
    (h : a.val = List.slice i.val j.val t.val) (pos : j.val = i.val + n)
    (input rest : List UInt8) (len : input.length = n)
    (eq : (bytes t.val).drop i.val = input ++ rest) :
    a.val.length = n ∧ bytes a.val = input ∧ (bytes t.val).drop j.val = rest := by
  have length := congrArg List.length eq
  simp only [List.length_drop, List.length_append, bytes_length, len] at length
  have after : (bytes t.val).drop j.val = rest := by rw [pos, ← List.drop_drop, eq, ← len, List.drop_left]
  have atPart : bytes a.val = input := by
    rw [h, List.slice, pos, Nat.add_sub_cancel_left]
    unfold bytes
    rw [List.map_take, List.map_drop]
    unfold bytes at eq
    rw [eq, ← len, List.take_left]
  exact ⟨by rw [← bytes_length, atPart, len], atPart, after⟩

/-- The same input prefix is accepted in front of any suffix. -/
theorem read_signer_complete (t : Slice U8) (i : Usize) (token rest : List UInt8) (s : Signer)
    (valid : Entry token s) (input : (bytes t.val).drop i.val = token ++ rest) :
    descriptor.read_signer t i ⦃ r => ∃ key j, r = Ok (key, j) ∧ Stored t key s ∧
      j.val = i.val + token.length ⦄ := by
  obtain ⟨⟨fp, path, pub, rfl, len, finger, parsed, plen, read⟩, metadata⟩ := valid
  have small := tpub_depth read
  rw [metadata.1] at small
  simp only [List.cons_append, List.append_assoc] at input
  have length := congrArg List.length input
  have suffixLen : (ascii "/<0;1>/*").length = 8 := rfl
  simp only [List.length_drop, List.length_append, List.length_cons, bytes_length,
    len, plen, suffixLen] at length
  unfold descriptor.read_signer
  simp only [lift, Std.bind_ok]
  step with expect_spec t i _ (by omega) as ⟨r, openPos⟩
  rcases r with start | e
  swap
  · exact False.elim (openPos _ input)
  question_mark
  obtain ⟨startPos, inside, opened⟩ := openPos
  change start.val = i.val + 1 at startPos
  change (bytes t.val).drop i.val = 91 :: (bytes t.val).drop start.val at opened
  have first := (List.cons.inj (opened.symm.trans input)).2
  step as ⟨room, hr⟩
  split
  · exfalso; scalar_tac
  step as ⟨p, hp⟩
  step as ⟨fp', hfp⟩
  obtain ⟨size, fpEq, atPath⟩ := block_exact t fp' start p 8 hfp hp _ _ len first
  step with fingerprint_spec fp' size as ⟨r, value⟩
  rw [fpEq, finger] at value
  rcases r with f | e
  swap
  · contradiction
  question_mark
  have fpValue := (Option.some.inj value).symm
  obtain ⟨r, result, d, c, j, rfl, depth, child, pos⟩ :=
    comes_back (read_origin_complete t p path _ _ parsed small atPath)
  rw [result]
  question_mark
  step with look t j as ⟨b, hb, _⟩
  have closing : (bytes t.val).drop j.val = 93 :: (pub ++ (ascii "/<0;1>/*" ++ rest)) := by
    rw [pos, ← List.drop_drop, atPath, List.drop_left]
  rw [closing] at hb
  have eq : b = 93#u8 := byte_injective hb
  simp only [eq, bne_self_eq_false, Bool.false_eq_true, ite_false]
  step as ⟨k, hk⟩
  step as ⟨free, hf⟩
  split
  · exfalso; scalar_tac
  step as ⟨z, hz⟩
  step as ⟨pub', hpub⟩
  have atKey : (bytes t.val).drop k.val = pub ++ (ascii "/<0;1>/*" ++ rest) := by
    rw [hk, ← List.drop_drop, closing]; rfl
  obtain ⟨pubLen, pubEq, suffixEq⟩ := block_exact t pub' k z 111 hpub hz _ _ plen atKey
  step with extended_key_spec pub' d c pubLen as ⟨r, decoded⟩
  rw [pubEq, read] at decoded
  rcases r with stored | e
  swap
  · exfalso
    refine decoded s.key rfl ⟨metadata.1.trans depth.symm, metadata.2.1.trans child.symm, ?_⟩
    intro zero
    apply metadata.2.2
    rw [depth, List.length_eq_zero_iff] at zero
    simp [zero]
  question_mark
  obtain ⟨key, same, _, point, chain⟩ := decoded
  cases Option.some.inj same
  step with expect_spec t z _ (by omega) as ⟨r, ending⟩
  rcases r with endPos | e
  swap
  · exact False.elim (ending rest suffixEq)
  question_mark
  have final : endPos.val = z.val + 8 := ending.1
  refine ⟨_, _, rfl, ⟨fpValue, point, chain, ?_, ⟨_, _, len, finger, parsed, ?_⟩, ?_⟩, ?_⟩
  · change start.val + 8 ≤ j.val ∧ j.val + 112 ≤ t.val.length
    omega
  · change ((bytes t.val).drop start.val).take (j.val - start.val) = _
    rw [first, ← List.append_assoc, List.take_left' (by simp [len]; omega)]
  · change tpub (((bytes t.val).drop (j.val + 1)).take 111) = _
    rw [← hk, atKey, List.take_left' plen]
    exact read
  · simp only [List.length_cons, List.length_append, len, plen, suffixLen]
    omega


theorem stored_display (d : descriptor.Descriptor) (i : Usize) (s : Signer)
    (key : descriptor.DescriptorSigner) (stored : Stored d.text key s)
    (inside : i.val < d.count.val) (small : d.count.val ≤ 5)
    (item : d.signers.val[i.val]? = some key) :
    ∃ origin pub,
      descriptor.Descriptor.signer d i = ok (some (key.fingerprint, origin, pub)) ∧
      8 ≤ origin.val.length ∧ fingerprint ((bytes origin.val).take 8) = some s.fingerprint ∧
      PathText ((bytes origin.val).drop 8) s.path ∧ tpub (bytes pub.val) = some s.key ∧
      shared_wallet.account_number origin ⦃ r => match r with
        | Ok a => a.val < 2 ^ 31 ∧ s.path = accountPath a.val
        | Err _ => ∀ a, a < 2 ^ 31 → s.path ≠ accountPath a ⦄ := by
  obtain ⟨fp, point, chain, ⟨lower, upper⟩, ⟨digits, path, len, dec, good, written⟩, parsed⟩ := stored
  have result : descriptor.Descriptor.signer d i ⦃ r =>
      ∃ origin pub, r = some (key.fingerprint, origin, pub) ∧
        bytes origin.val = digits ++ path ∧ tpub (bytes pub.val) = some s.key ⦄ := by
    unfold descriptor.Descriptor.signer
    simp only [descriptor.MAX_SIGNERS]
    split
    · exfalso; scalar_tac
    split
    · exfalso; scalar_tac
    step as ⟨k, hk⟩
    have same : k = key := hk.trans (List.getElem?_eq_some_iff.mp item).choose_spec
    rw [same]
    split
    · exfalso; scalar_tac
    split
    · exfalso; scalar_tac
    step as ⟨room, hr⟩
    split
    · exfalso; scalar_tac
    step as ⟨origin, ho⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨pub, hp⟩
    refine ⟨origin, pub, rfl, ?_, ?_⟩
    · simpa [ho, List.slice, bytes, List.map_take, List.map_drop] using written
    · have width : k.val - (key.origin_end.val + 1) = 111 := by omega
      simpa [hp, List.slice, width, hj, bytes, List.map_take, List.map_drop] using parsed
  obtain ⟨r, call, origin, pub, rfl, value, tpubEq⟩ := comes_back result
  have width : 8 ≤ origin.val.length := by rw [← bytes_length, value, List.length_append, len]; omega
  have pathOk : PathText ((bytes origin.val).drop 8) s.path := by
    rw [value, ← len, List.drop_left]; exact good
  exact ⟨origin, pub, call, width, by rw [value, List.take_left' len, dec], pathOk, tpubEq,
    account_number_spec origin width s.path pathOk⟩

end Proofs.Shared

