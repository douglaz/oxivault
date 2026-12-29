import OxivaultSigner.Proofs.DescriptorChecksum
import OxivaultSigner.Proofs.Laws

/-! # Decoding a Base58 digit into the 82-byte extended key -/

open Aeneas Aeneas.Std Result core_rs
open core.result.Result (Ok Err)
open Spec Meaning

namespace Proofs.Shared

private theorem big_last (a : List U8) (b : U8) :
    big (a ++ [b]) = big a * 256 + b.val := by
  simp [big, bytes, ofBigEndian_append, byte_toNat]

private theorem push_loop (it : core.ops.range.Range Usize) (a : Array U8 82#usize)
    (carry : U16) (last : it.end.val = 82) (le : it.start.val ≤ 82)
    (small : carry.val < 58) :
    descriptor.push_base58_loop it a carry ⦃ out hi =>
      let n := 82 - it.start.val
      out.val.drop n = a.val.drop n ∧
      big (out.val.take n) + 256 ^ n * hi.val = 58 * big (a.val.take n) + carry.val ⦄ := by
  unfold descriptor.push_base58_loop
  step as ⟨ o, next, h ⟩
  rcases h with ⟨ more, rfl, hs, he ⟩ | ⟨ done, rfl ⟩
  · simp only
    step as ⟨ j, hj ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ v, hv ⟩
    have eq : v.val = b.val := by scalar_tac
    step as ⟨ prod, hp ⟩
    step as ⟨ full, hf ⟩
    step as ⟨ lo, hl ⟩
    step as ⟨ x, hx ⟩
    have low : x.val = lo.val := by scalar_tac
    step as ⟨ updated, hu ⟩
    step as ⟨ rest, hr ⟩
    have limit : rest.val < 58 := by scalar_tac
    have value : x.val + 256 * rest.val = 58 * b.val + carry.val := by omega
    apply WP.spec_mono (push_loop next updated rest (by rw [he, last]) (by omega) limit)
    rintro ⟨out, hi⟩ ih
    simp only [WP.uncurry'_pair, show 82 - next.start.val = j.val by omega,
      show 82 - it.start.val = j.val + 1 by omega, hu, Array.set_val_eq,
      List.take_set_of_le (Nat.le_refl j.val)] at ih ⊢
    have inside : j.val < a.val.length := by simp; omega
    have inside' : j.val < out.val.length := by simp; omega
    have same := ih.1
    rw [List.drop_eq_getElem_cons inside', List.drop_eq_getElem_cons (i := j.val) (l := a.val.set j.val x) (by simpa using inside),
      List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self _)] at same
    obtain ⟨here, later⟩ := List.cons.inj same
    refine ⟨later, ?_⟩
    rw [List.take_succ_eq_append_getElem inside', List.take_succ_eq_append_getElem inside,
      here, ← hb, big_last, big_last, pow_succ]
    calc
      _ = 256 * (big (out.val.take j.val) + 256 ^ j.val * hi.val) + x.val := by ring
      _ = _ := by rw [ih.2]; omega
  · have eq : 82 - it.start.val = 0 := by omega
    simp [eq, big, bytes, ofBigEndian, ofLittleEndian]
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega

/-- A full carry out of the high byte is precisely overflow, even at the boundary. -/
@[step]
theorem push_spec (a : Array U8 82#usize) (d : U16) (small : d.val < 58) :
    descriptor.push_base58 a d ⦃ answer => match answer with
      | Ok out => big out.val = 58 * big a.val + d.val
      | Err _ => 256 ^ 82 ≤ 58 * big a.val + d.val ⦄ := by
  unfold descriptor.push_base58
  step with push_loop ⟨0#usize, 82#usize⟩ a d rfl (by simp) small as ⟨ out, hi, _, value ⟩
  have eq : big out.val + 256 ^ 82 * hi.val = 58 * big a.val + d.val := by
    simpa [List.take_of_length_le] using value
  split
  · rename_i nonzero
    have nz : hi.val ≠ 0 := by simpa using nonzero
    simp only [WP.spec_ok]
    omega
  · rename_i zero
    have z : hi.val = 0 := by simpa using zero
    simpa [z] using eq

private def Fields (a : List UInt8) (d : U8) (c : U32) : Prop :=
  a.take 4 = [4, 53, 135, 207] ∧ a.drop 78 = (hash256 (a.take 78)).take 4 ∧
    a[4]? = some (byte d) ∧ (a.drop 9).take 4 = bigEndian 4 c.val ∧
    (d.val = 0 → (a.drop 5).take 4 = [0, 0, 0, 0])

private def Final (a : List UInt8) (d : U8) (c : U32) :
    core.result.Result descriptor.ExtendedPublicKey refusal.Refusal → Prop
  | Ok k => Fields a d c ∧ bytes k.point.val = (a.drop 45).take 33 ∧
      bytes k.chain.val = (a.drop 13).take 32
  | Err _ => ¬ Fields a d c

private theorem ne_default (a b : Slice U8) :
    core.cmp.PartialEq.ne.trait_default
      (core_rs.Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b ⦃ r =>
      r = true ↔ bytes a.val ≠ bytes b.val ⦄ := by
  exact slice_ne_spec a b

set_option maxHeartbeats 800000 in
private theorem final_fields (it : core.slice.iter.Iter U8) (d : U8) (c : U32)
    (a : Array U8 82#usize) (done : it.slice.val.length ≤ it.i) :
    descriptor.extended_key_loop it d c a ⦃ r => Final (bytes a.val) d c r ⦄ := by
  unfold descriptor.extended_key_loop
  step as ⟨ o, next, h ⟩
  rcases h with ⟨ more, rfl, _, _ ⟩ | ⟨ _, rfl ⟩
  · omega
  simp only [lift, Std.bind_ok]
  step as ⟨ version, hv ⟩
  step as ⟨ b, hb ⟩
  have versionTest : b = true ↔ (bytes a.val).take 4 ≠ [4, 53, 135, 207] := by
    rw [hb, hv, Array.val_to_slice, Array.val_to_slice]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, bytes, List.map_take, Array.make]
    rfl
  split
  · rename_i bad
    simp only [WP.spec_ok, Final]
    exact fun f => versionTest.mp bad f.1
  rename_i good
  have v := not_ne_iff.mp (mt versionTest.mpr good)
  step as ⟨ suffix, hs ⟩
  step as ⟨ payload, hp ⟩
  step as ⟨ hash, hh ⟩
  step as ⟨ check, hc ⟩
  step with ne_default suffix check as ⟨ wrong, hw ⟩
  have sumTest : wrong = true ↔
      (bytes a.val).drop 78 ≠ (hash256 ((bytes a.val).take 78)).take 4 := by
    rw [hw, hs, hc, Array.val_to_slice, Array.val_to_slice]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, bytes, List.map_take, List.map_drop]
    simp only [bytes, hp, Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero,
      List.map_take] at hh
    rw [hh]
  split
  · rename_i bad
    simp only [WP.spec_ok, Final]
    exact fun f => sumTest.mp bad f.2.1
  rename_i correct
  have sum := not_ne_iff.mp (mt sumTest.mpr correct)
  step as ⟨ depth, hd ⟩
  have depthTest : (bytes a.val)[4]? = some (byte d) ↔ depth = d := by
    rw [bytes, List.getElem?_map, List.getElem?_eq_getElem (by simp), Option.map_some,
      Option.some.injEq, byte_injective.eq_iff, hd]
  split
  · rename_i bad
    simp only [WP.spec_ok, Final]
    exact fun f => (by simpa using bad : depth ≠ d) (depthTest.mp f.2.2.1)
  rename_i correctDepth
  have de := depthTest.mpr (UScalar.eq_of_val_eq (by simpa using correctDepth))
  step as ⟨ child, hchild ⟩
  step as ⟨ differs, hdif ⟩
  have childTest : differs = true ↔ (bytes a.val |>.drop 9).take 4 ≠ bigEndian 4 c.val := by
    rw [hdif, hchild, Array.val_to_slice, Array.val_to_slice, Derive.be_u32]
    simp [bytes, List.slice]
  split
  · rename_i bad
    simp only [WP.spec_ok, Final]
    exact fun f => childTest.mp bad f.2.2.2.1
  rename_i same
  have ce := not_ne_iff.mp (mt childTest.mpr same)
  split
  case' isTrue root =>
    step as ⟨ parent, hparent ⟩
    step as ⟨ nz, hnz ⟩
    have parentTest : nz = true ↔ (bytes a.val |>.drop 5).take 4 ≠ [0, 0, 0, 0] := by
      rw [hnz, hparent, Array.val_to_slice, Array.val_to_slice, Array.repeat_val]
      simp only [bytes, List.slice, List.map_take, List.map_drop]
      rfl
    split
    · rename_i bad
      simp only [WP.spec_ok, Final]
      exact fun f => parentTest.mp bad (f.2.2.2.2 (by rw [root]; rfl))
    rename_i zero
    have fields : Fields (bytes a.val) d c :=
      ⟨v, sum, de, ce, fun _ => not_ne_iff.mp (mt parentTest.mpr zero)⟩
  case' isFalse nonroot =>
    have fields : Fields (bytes a.val) d c :=
      ⟨v, sum, de, ce, fun eq => False.elim (nonroot (UScalar.eq_of_val_eq eq))⟩

  all_goals
    simp only [Array.to_slice_mut]
    step as ⟨ point, hpoint ⟩
    have lp : point.val.length = 33 := by simp [hpoint, List.slice]
    rw [Derive.copy_whole _ _ _ (by simp [Array.val_to_slice, lp])]
    simp only [Std.bind_ok]
    step as ⟨ chain, hchain ⟩
    have lc : chain.val.length = 32 := by simp [hchain, List.slice]
    rw [Derive.copy_whole _ _ _ (by simp [Array.val_to_slice, lc])]
    simp only [Std.bind_ok, WP.spec_ok, Final]
    refine ⟨fields, ?_, ?_⟩
    · rw [Array.from_slice_val _ _ (by simp [lp])]
      simp [bytes, hpoint, Array.val_to_slice, List.slice]
    · rw [Array.from_slice_val _ _ (by simp [lc])]
      simp [bytes, hchain, Array.val_to_slice, List.slice]

private def decode (n : Nat) (text : List UInt8) : Option Nat := do
  let digits ← text.mapM (fun x => Spec.Shared.base58Alphabet.idxOf? x)
  return digits.foldl (fun a x => 58 * a + x) n

private theorem decode_cons (n : Nat) (x : UInt8) (xs : List UInt8) :
    decode n (x :: xs) = (Spec.Shared.base58Alphabet.idxOf? x).bind
      (fun d => decode (58 * n + d) xs) := by
  unfold decode
  rw [List.mapM_cons]
  cases Spec.Shared.base58Alphabet.idxOf? x <;>
    cases xs.mapM (fun b => Spec.Shared.base58Alphabet.idxOf? b) <;> rfl

private theorem growing {n result : Nat} {xs : List UInt8}
    (h : decode n xs = some result) : n ≤ result := by
  induction xs generalizing n with
  | nil => simpa [decode] using (show n = result from Option.some.inj h).le
  | cons x xs ih =>
    rw [decode_cons, Option.bind_eq_some_iff] at h
    obtain ⟨d, _, later⟩ := h
    exact Nat.le_trans (by omega) (ih later)

private def Decoded (n : Option Nat) (d : U8) (c : U32)
    (r : core.result.Result descriptor.ExtendedPublicKey refusal.Refusal) : Prop :=
  match n with
  | some v => if v < 256 ^ 82 then Final (bigEndian 82 v) d c r else ∃ e, r = Err e
  | none => ∃ e, r = Err e

private theorem alphabet : bytes descriptor.BASE58.val = Spec.Shared.base58Alphabet := by
  simp only [descriptor.BASE58, Array.make, bytes]
  rfl

private theorem decode_loop (it : core.slice.iter.Iter U8) (d : U8) (c : U32)
    (a : Array U8 82#usize) :
    descriptor.extended_key_loop it d c a ⦃ r =>
      Decoded (decode (big a.val) (bytes (it.slice.val.drop it.i))) d c r ⦄ := by
  by_cases more : it.i < it.slice.val.length
  · unfold descriptor.extended_key_loop
    step as ⟨ o, next, h ⟩
    rcases h with ⟨ _, rfl, hs, hi ⟩ | ⟨ done, rfl ⟩
    swap
    · omega
    rw [List.drop_eq_getElem_cons more, bytes, List.map_cons, decode_cons]
    simp only [lift, Std.bind_ok]
    step as ⟨ pos, hp ⟩
    rw [Array.val_to_slice, alphabet] at hp
    rw [← hp]
    cases pos with
    | none => simp [Decoded]
    | some p =>
      have lt : p.val < 58 := by
        have h := (List.idxOf?_eq_some_iff.mp hp.symm).choose
        rw [← alphabet, bytes_length] at h
        simpa using h
      simp only [Option.map_some, Option.bind_some]
      have cast : (UScalar.cast .U16 p).val = p.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by scalar_tac)
      step with push_spec a (UScalar.cast .U16 p) (by omega) as ⟨ answer, hv ⟩
      rcases answer with v | e
      · question_mark
        rw [cast] at hv
        simpa only [hs, hi, hv, bytes] using decode_loop next d c v
      · question_mark
        rw [cast] at hv
        unfold Decoded
        split
        · rename_i eq
          have large := hv.trans (growing eq)
          rw [ite_eq_right (Nat.not_lt_of_le large)]
          exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
  · have done := Nat.le_of_not_gt more
    have len : (bytes a.val).length = 82 := by simp [bytes]
    have fits := ofBigEndian_lt (bytes a.val)
    rw [len] at fits
    simp only [List.drop_eq_nil_of_le done, bytes, List.map_nil]
    change descriptor.extended_key_loop it d c a ⦃ r => Decoded (some (big a.val)) d c r ⦄
    simp only [Decoded, big, ite_eq_left fits, Derive.bigEndian_of _ _ len]
    exact final_fields it d c a done
termination_by it.slice.val.length - it.i
decreasing_by rw [hs, hi]; omega

private theorem zeroes (n : Nat) : big (List.replicate n 0#u8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, big_cons, ih]

private theorem decoded_spec (text : Slice U8) (d : U8) (c : U32) :
    descriptor.extended_key text d c ⦃ r =>
      Decoded (Spec.Shared.base58 (bytes text.val)) d c r ⦄ := by
  unfold descriptor.extended_key
  step as ⟨ it, hs, hi ⟩
  apply WP.spec_mono (decode_loop it d c _)
  intro r hr
  rw [hs, hi, List.drop_zero, Array.repeat_val, zeroes] at hr
  exact hr

/-- Depth and child must match the origin. At depth zero the parent fingerprint is zero. -/
def Metadata (d : U8) (c : U32) (k : Spec.Shared.ExtendedPublicKey) : Prop :=
  k.depth = d.val ∧ k.child = c.val ∧ (d.val = 0 → k.parent = [0, 0, 0, 0])

private def layout (a : List UInt8) : Spec.Shared.ExtendedPublicKey :=
  let b := a.take 78
  { point := b.drop 45
    chain := (b.drop 13).take 32
    depth := ofBigEndian ((b.drop 4).take 1)
    parent := (b.drop 5).take 4
    child := ofBigEndian ((b.drop 9).take 4) }

private theorem four (a : List UInt8) (len : a.length = 4) (c : U32) :
    ofBigEndian a = c.val ↔ a = bigEndian 4 c.val := by
  constructor
  · intro h
    rw [← h, Derive.bigEndian_of _ _ len]
  · intro h
    rw [h, Laws.of_bigEndian _ _ (by scalar_tac)]

private theorem fields_iff (a : List UInt8) (len : a.length = 82) (d : U8) (c : U32) :
    Fields a d c ↔
      (a.take 4 = [4, 53, 135, 207] ∧ a.drop 78 = (hash256 (a.take 78)).take 4) ∧
      Metadata d c (layout a) := by
  have lt : 4 < a.length := by omega
  have depth : ofBigEndian ((a.drop 4).take 1) = d.val ↔ a[4]? = some (byte d) := by
    rw [List.drop_eq_getElem_cons lt, List.getElem?_eq_getElem lt]
    change a[4].toNat + 256 * 0 = d.val ↔ some a[4] = some (byte d)
    simp [← UInt8.toNat_inj, byte_toNat]
  simp only [Fields, Metadata, layout, List.drop_take, List.take_take, Nat.reduceSub,
    show min 1 74 = 1 by decide, show min 4 69 = 4 by decide, show min 4 73 = 4 by decide,
    depth, four ((a.drop 9).take 4) (by simp [len]) c, and_assoc]

def Decodes (d : U8) (c : U32) (k : Option Spec.Shared.ExtendedPublicKey) :
    core.result.Result descriptor.ExtendedPublicKey refusal.Refusal → Prop
  | Ok stored => ∃ key, k = some key ∧ Metadata d c key ∧
      bytes stored.point.val = key.point ∧ bytes stored.chain.val = key.chain
  | Err _ => ∀ key, k = some key → ¬ Metadata d c key

/-- The key reader is called only on the 111 characters between origin and suffix. -/
theorem extended_key_spec (text : Slice U8) (d : U8) (c : U32)
    (length : text.val.length = 111) :
    descriptor.extended_key text d c ⦃ r =>
      Decodes d c (Spec.Shared.tpub (bytes text.val)) r ⦄ := by
  apply WP.spec_mono (decoded_spec text d c)
  intro r hr
  unfold Spec.Shared.tpub
  cases hn : Spec.Shared.base58 (bytes text.val) with
  | none =>
    rw [hn] at hr
    obtain ⟨_, rfl⟩ := hr
    simp [Decodes]
  | some n =>
    simp only [hn, Decoded] at hr
    simp only [Option.bind_eq_bind, Option.bind_some, bytes_length, length, ne_eq,
      not_true_eq_false, false_or, ge_iff_le]
    by_cases fit : n < 256 ^ 82
    swap
    · rw [ite_eq_right fit] at hr
      obtain ⟨_, rfl⟩ := hr
      rw [ite_eq_left (Nat.le_of_not_gt fit)]
      simp [Decodes]
    rw [ite_eq_left fit] at hr
    rw [ite_eq_right (Nat.not_le_of_lt fit)]
    generalize ha : bigEndian 82 n = a at hr ⊢
    have size : a.length = 82 := by
      rw [← ha, bigEndian, List.length_reverse]
      exact littleEndian_length _ _
    simp only [List.take_take, show min 4 78 = 4 by decide]
    rcases r with stored | e
    · obtain ⟨f, hp, hc⟩ := hr
      have ⟨⟨version, sum⟩, originMatch⟩ := (fields_iff a size d c).mp f
      refine ⟨layout a, ?_, originMatch, ?_, ?_⟩
      · rw [ite_eq_right (not_or.mpr ⟨not_not.mpr version, not_not.mpr sum⟩)]
        rfl
      · simpa [layout, List.drop_take] using hp
      · simpa [layout, List.drop_take, List.take_take] using hc
    · intro key h originMatch
      split at h
      · contradiction
      · rename_i good
        obtain rfl := Option.some.inj h
        exact hr ((fields_iff a size d c).mpr ⟨by simpa only [not_or, not_not] using good, originMatch⟩)

end Proofs.Shared
