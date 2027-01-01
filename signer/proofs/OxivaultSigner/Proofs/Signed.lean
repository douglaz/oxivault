import OxivaultSigner.Proofs.Review
import OxivaultSigner.Spec.Signed

/-! # Writing the signed file -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal)

namespace Proofs

open Spec

/-! ## Writing bytes one after the other -/

/-- The memory holds the bytes `s` up to position `at'`. -/
def Written (out : Slice U8) (at' : Usize) (s : List UInt8) : Prop :=
  at'.val = s.length ∧ (Meaning.bytes out.val).take s.length = s

theorem Written.le {out : Slice U8} {at' : Usize} {s : List UInt8} (h : Written out at' s) :
    s.length ≤ out.val.length := by
  have := congrArg List.length h.2
  simp only [List.length_take, bytes_length] at this
  omega

theorem put_spec (out : Slice U8) (at' : Usize) (b : Slice U8) (s : List UInt8)
    (h : Written out at' s) :
    core_rs.signed.put out at' b ⦃ r out' => out'.val.length = out.val.length ∧
      match r with
      | .Ok next => Written out' next (s ++ Meaning.bytes b.val)
      | .Err _ => out.val.length < (s ++ Meaning.bytes b.val).length ⦄ := by
  have le := h.le
  have h1 := h.1
  unfold core_rs.signed.put
  step as ⟨ room, h_room ⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair, List.length_append, bytes_length, true_and]
    scalar_tac
  step as ⟨ last, h_last ⟩
  step as ⟨ part, back, h2, h2', h_back ⟩
  have e1 : part.len = b.len := by scalar_tac
  simp only [core.slice.Slice.copy_from_slice, e1, ite_true, Std.bind_ok, WP.spec_ok,
    WP.uncurry'_pair, h_back]
  have fits : at'.val + b.val.length ≤ out.val.length := by scalar_tac
  refine ⟨ by simp, by simp [h_last, h1, bytes_length], ?_ ⟩
  have whole : (out.val.setSlice! at'.val b.val).take (at'.val + b.val.length) =
      out.val.take at'.val ++ b.val := by
    simp only [List.setSlice!]
    have : min b.val.length (out.val.length - at'.val) = b.val.length := by omega
    rw [this, List.take_length]
    rw [List.take_append_of_le_length (by simp; try omega)]
    exact List.take_of_length_le (by simp)
  have len : (s ++ Meaning.bytes b.val).length = at'.val + b.val.length := by
    simp [bytes_length, h1]
  rw [len, Slice.setSlice!_val, Meaning.bytes, ← List.map_take, whole, List.map_append,
    List.map_take, h1]
  exact congrArg (· ++ _) h.2

theorem one_byte (x : U8) : Meaning.bytes (Array.make 1#usize [x]).to_slice.val =
    [UInt8.ofNat x.val] := by
  rw [Array.val_to_slice]
  simp only [Array.make, Meaning.bytes, Array.from_val, List.map_cons, List.map_nil,
    List.cons.injEq, and_true]
  apply UInt8.toNat_inj.mp
  have : x.val < 256 := by scalar_tac
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt this]
  rfl

theorem byte_of_usize (x : Usize) (h : x.val < 256) : (UScalar.cast .U8 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

/-! ## One input -/

theorem fields_spec (map : Slice U8) (m : Map) (tail : List UInt8) (f : m.Fits)
    (small : m.length ≤ maxFields) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.psbt.fields map ⦃ r => ∃ s, r = .Ok s ∧
      Meaning.bytes s.val = m.flatMap Pair.bytes ⦄ := by
  unfold core_rs.psbt.fields
  step as ⟨ r0, h0 ⟩
  step as ⟨ r, r1, h1 ⟩
  rcases r with u | e
  swap
  · exact absurd (h0.trans h) (h1 _ _ (short ⟨ f, small ⟩))
  question_mark
  obtain ⟨ m', f', h1 ⟩ := h1
  obtain ⟨ rfl, - ⟩ := unique_fields _ _ _ _ f.1 f'.1 ((h0.trans h).symm.trans h1)
  step with since_spec r1 map m.bytes (by rw [← h0, h1]) as ⟨ whole, h2 ⟩
  have len := congrArg List.length h2
  simp only [bytes_length, Map.bytes, List.length_append, List.length_singleton] at len
  step as ⟨ n, hn ⟩
  step as ⟨ s, hs ⟩
  have size : n.val = (m.flatMap Pair.bytes).length := by
    have : whole.len.val = whole.val.length := by simp
    omega
  have cut : s.val = whole.val.take n.val := by simp_all [List.slice]
  refine ⟨ s, rfl, ?_ ⟩
  rw [cut, Meaning.bytes, List.map_take]
  have : whole.val.map Meaning.byte = m.flatMap Pair.bytes ++ [0x00] := h2
  rw [this, List.take_append_of_le_length (by omega)]
  exact List.take_of_length_le (by omega)

theorem signature_key_spec (public_key : Slice U8) (len : public_key.val.length = 33) :
    core_rs.signed.signature_key public_key ⦃ k =>
      Meaning.bytes k.val = 0x02 :: Meaning.bytes public_key.val ⦄ := by
  unfold core_rs.signed.signature_key
  step as ⟨ s, back, h2, h2', h_back ⟩
  have e1 : s.len = public_key.len := by scalar_tac
  simp only [core.slice.Slice.copy_from_slice, e1, ite_true, Std.bind_ok, WP.spec_ok]
  rw [h_back]
  have whole : ((Array.repeat 34#usize core_rs.signed.PARTIAL_SIGNATURE).val).setSlice! 1
      public_key.val = 2#u8 :: public_key.val := by
    simp [List.setSlice!, Array.repeat_val, core_rs.signed.PARTIAL_SIGNATURE, List.replicate, len]
  exact congrArg Meaning.bytes whole

/-- The key of the new field, as the file writes it. -/
theorem partialSig_key (publicKey der : List UInt8) :
    (partialSig publicKey der).key = 0x02 :: publicKey := by
  simp [partialSig, Pair.key, inPartialSig, compactSize, littleEndian]

theorem field_key (k : Key) (value : List UInt8) :
    (signatureField k value).key = (signatureField k []).key := by
  unfold signatureField
  split
  · rfl
  · rw [partialSig_key, partialSig_key]

/-- No field of the map has the key we will write. -/
def NoneYet (m : Map) (k : Key) : Prop :=
  ∀ f ∈ m, f.key ≠ (signatureField k []).key

/-- Length bounds for the shared buffer. Both encodings fit. -/
def FitsBuffer (s : core_rs.signed.Signature) : Prop := 8 ≤ s.length.val ∧ s.length.val ≤ 72

theorem small_script {b : List UInt8} (h : b.length < 0xfd) :
    scriptBytes b = UInt8.ofNat b.length :: b := by
  simp [scriptBytes, compactSize, h, littleEndian, Nat.mod_eq_of_lt (show b.length < 256 by omega)]

theorem write_field_spec (map key value suffix out : Slice U8) (start : Usize)
    (m : Map) (tail : List UInt8) (fm : m.Fits) (small : m.length ≤ maxFields)
    (h3 : Meaning.bytes map.val = m.bytes ++ tail) (k : Key) (v : List UInt8)
    (hk : Meaning.bytes key.val = (signatureField k v).key)
    (hv : Meaning.bytes value.val ++ Meaning.bytes suffix.val = (signatureField k v).value)
    (short_key : key.val.length < 0xfd) (size : value.val.length + suffix.val.length < 0xfd)
    (s : List UInt8) (written : Written out start s) :
    core_rs.signed.write_field map key value suffix out start ⦃ r out' =>
      out'.val.length = out.val.length ∧
      match r with
      | .Ok next => NoneYet m k ∧ Written out' next (s ++ Map.bytes (m ++ [signatureField k v]))
      | .Err _ => NoneYet m k → out.val.length < (s ++ Map.bytes (m ++ [signatureField k v])).length ⦄ := by
  unfold core_rs.signed.write_field
  simp only [lift, Std.bind_ok]
  step as ⟨ r, h4 ⟩
  rw [hk, field_key] at h4
  rcases r with (_ | _) | e
  rotate_left
  · question_mark
    simp only [ite_true, WP.spec_ok, WP.uncurry'_pair, true_and]
    intro none_yet
    obtain ⟨ f, hf, e ⟩ := h4 m tail fm.1 h3
    exact (none_yet f hf e).elim
  · exact absurd h3 (h4 m tail fm.1)
  question_mark
  have none_yet : NoneYet m k := by
    obtain ⟨ m', tail', f', e, n ⟩ := h4
    obtain ⟨ rfl, - ⟩ := unique_fields _ _ _ _ fm.1 f' (h3.symm.trans e)
    exact n
  have pieces : Map.bytes (m ++ [signatureField k v]) = m.flatMap Pair.bytes ++
      [UInt8.ofNat key.val.length] ++ Meaning.bytes key.val ++
      [UInt8.ofNat (value.val.length + suffix.val.length)] ++ Meaning.bytes value.val ++
      Meaning.bytes suffix.val ++ [0] := by
    simp only [Map.bytes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Pair.bytes, ← hk, ← hv]
    rw [small_script (by rw [bytes_length]; exact short_key),
      small_script (by rw [List.length_append, bytes_length, bytes_length]; exact size)]
    simp [bytes_length]
  rw [pieces]
  simp only [Bool.false_eq_true, ite_false, none_yet, true_and, true_implies]
  step with fields_spec map m tail fm small h3 as ⟨ r, body, h_body, h5 ⟩
  subst h_body
  question_mark
  step with put_spec out start body s written as ⟨ r, out1, l1, w1 ⟩
  rw [h5] at w1
  rcases r with a1 | e
  swap
  · question_mark
    refine ⟨ l1, ?_ ⟩
    simp only [List.length_append] at w1 ⊢; omega
  question_mark
  step with put_spec out1 a1 _ _ w1 as ⟨ r, out2, l2, w2 ⟩
  rw [one_byte, byte_of_usize _ (by scalar_tac), Slice.len_val, Slice.length] at w2
  rcases r with a2 | e
  swap
  · question_mark
    refine ⟨ l2.trans (l1), ?_ ⟩
    simp only [List.length_append] at w2 ⊢; omega
  question_mark
  step with put_spec out2 a2 _ _ w2 as ⟨ r, out3, l3, w3 ⟩
  rcases r with a3 | e
  swap
  · question_mark
    refine ⟨ l3.trans (l2.trans (l1)), ?_ ⟩
    simp only [List.length_append] at w3 ⊢; omega
  question_mark
  step as ⟨ length, hlen ⟩
  have eq : length.val = value.val.length + suffix.val.length := by scalar_tac
  step with put_spec out3 a3 _ _ w3 as ⟨ r, out4, l4, w4 ⟩
  rw [one_byte, byte_of_usize _ (by scalar_tac), eq] at w4
  rcases r with a4 | e
  swap
  · question_mark
    refine ⟨ l4.trans (l3.trans (l2.trans (l1))), ?_ ⟩
    simp only [List.length_append] at w4 ⊢; omega
  question_mark
  step with put_spec out4 a4 _ _ w4 as ⟨ r, out5, l5, w5 ⟩
  rcases r with a5 | e
  swap
  · question_mark
    refine ⟨ l5.trans (l4.trans (l3.trans (l2.trans (l1)))), ?_ ⟩
    simp only [List.length_append] at w5 ⊢; omega
  question_mark
  step with put_spec out5 a5 _ _ w5 as ⟨ r, out6, l6, w6 ⟩
  rcases r with a6 | e
  swap
  · question_mark
    refine ⟨ l6.trans (l5.trans (l4.trans (l3.trans (l2.trans (l1))))), ?_ ⟩
    simp only [List.length_append] at w6 ⊢; omega
  question_mark
  apply WP.spec_mono (put_spec out6 a6 _ _ w6)
  rintro ⟨ r, out7 ⟩ ⟨ l7, w7 ⟩
  have len : out6.val.length = out.val.length := l6.trans (l5.trans (l4.trans (l3.trans (l2.trans (l1)))))
  refine ⟨ l7.trans len, ?_ ⟩
  have zero : Meaning.bytes (Array.make 1#usize [0#u8]).to_slice.val = [0] := rfl
  rcases r with a7 | e <;> simpa only [zero, List.append_assoc, len] using w7

theorem write_input_spec (file : core_rs.psbt.Psbt) (w : core_rs.keys.Wallet) (i : Usize)
    (signatures : Slice core_rs.signed.Signature) (out : Slice U8) (start : Usize) (p : Psbt)
    (t : Spec.Transaction) (h : IsFile file p t) (sg : core_rs.signed.Signature)
    (hs : signatures.val[i.val]? = some sg) (m : Map) (input : Spec.Input) (o : Spec.Output)
    (key : Key) (hm : p.inputs[i.val]? = some m) (hi : t.inputs[i.val]? = some input)
    (own : SpendsOwn (Meaning.wallet w) m input o key) (s : List UInt8)
    (written : Written out start s) :
    core_rs.signed.write_input file w i signatures out start ⦃ r out' =>
      out'.val.length = out.val.length ∧
      match r with
      | .Ok next => FitsBuffer sg ∧ NoneYet m key ∧ Written out' next
          (s ++ Map.bytes (m ++ [signatureField key (Meaning.signature sg)]))
      | .Err _ => FitsBuffer sg → NoneYet m key → out.val.length <
          (s ++ Map.bytes (m ++ [signatureField key (Meaning.signature sg)])).length ⦄ := by
  unfold core_rs.signed.write_input
  obtain ⟨ lt, at_i ⟩ := List.getElem?_eq_some_iff.mp hs
  step as ⟨ sg', h_sg ⟩
  obtain rfl : sg' = sg := by rw [h_sg]; exact at_i
  have short : core_rs.signed.SHORTEST.val = 8 := by simp [core_rs.signed.SHORTEST]
  have long : core_rs.signed.LONGEST.val = 72 := by simp [core_rs.signed.LONGEST]
  split
  · rename_i n
    simp only [WP.spec_ok, WP.uncurry'_pair, true_and]
    rw [UScalar.lt_equiv, short] at n
    exact fun d => absurd d.1 (by omega)
  split
  · rename_i n
    simp only [WP.spec_ok, WP.uncurry'_pair, true_and]
    rw [gt_iff_lt, UScalar.lt_equiv, long] at n
    exact fun d => absurd d.2 (by omega)
  rename_i n1 n2
  rw [UScalar.lt_equiv, short] at n1
  rw [gt_iff_lt, UScalar.lt_equiv, long] at n2
  have der : FitsBuffer sg' := ⟨ by omega, by omega ⟩
  step with spent_spec file w i p t h as ⟨ r, h1 ⟩
  rcases r with sp | e
  swap
  · exact absurd own (h1 m input hm hi o key)
  question_mark
  obtain ⟨ m', input', o', hm', hi', own', - ⟩ := h1
  obtain rfl := Option.some.inj (hm.symm.trans hm')
  obtain rfl := Option.some.inj (hi.symm.trans hi')
  obtain ⟨ -, rfl ⟩ := spendsOwn_unique own own'
  step with input_map_spec file i p t h as ⟨ r, h3 ⟩
  rcases r with map | e
  swap
  · simp [List.getElem?_eq_none h3] at hm
  question_mark
  obtain ⟨ m', tail, hm', fm, h3 ⟩ := h3
  obtain rfl := Option.some.inj (hm.symm.trans hm')
  have small := h.small.inputs m (List.mem_of_getElem? hm)
  step as ⟨ value, hpart ⟩
  have part : Meaning.bytes value.val = Meaning.signature sg' := by
    rw [Meaning.signature]
    simp_all [List.slice]
  have len : value.val.length ≤ 72 := by
    rw [← bytes_length, part]
    simp only [Meaning.signature, bytes_length, List.length_take]
    omega
  simp only [der, true_and, true_implies, lift, Std.bind_ok]
  split
  · rename_i tap
    refine write_field_spec _ _ _ _ _ _ m tail fm small h3 (Meaning.key sp.key) (Meaning.signature sg') ?_ ?_ ?_ ?_ s written
    · simp only [signatureField, Meaning.key, Meaning.path, tap, ite_true]
      rfl
    · rw [part]
      simp only [signatureField, Meaning.key, Meaning.path, tap, ite_true, tapKeySig]
      change Meaning.signature sg' ++ [] = _
      rw [List.append_nil]
    · simp
    · simp; omega
  · rename_i legacy
    step with signature_key_spec sp.key.public_key.to_slice (by simp [Array.val_to_slice]) as ⟨ field, hf ⟩
    rw [Array.val_to_slice] at hf
    refine write_field_spec _ _ _ _ _ _ m tail fm small h3 (Meaning.key sp.key) (Meaning.signature sg') ?_ ?_ ?_ ?_ s written
    · simp [signatureField, Meaning.key, Meaning.path, Spec.originKey, legacy, partialSig_key, Array.val_to_slice, hf]
    · rw [part]
      simp only [signatureField, Meaning.key, Meaning.path, legacy, Bool.false_eq_true, ite_false, partialSig]
      simp [Array.val_to_slice, Array.make, Meaning.bytes, Meaning.byte, core_rs.digest.SIGHASH_ALL, sighashAll]
    · simp
    · simp; omega

/-! ## All inputs -/

section
variable (p : Psbt) (owners : List Key) (signatures : Slice core_rs.signed.Signature)

/-- From position `n` on, every signature has a possible length, and is the first for its key. -/
def Ready (n : Nat) : Prop :=
  ∀ i, n ≤ i → ∀ sg m key, signatures.val[i]? = some sg → p.inputs[i]? = some m →
    owners[i]? = some key → FitsBuffer sg ∧ NoneYet m key

/-- The maps with their signatures, from position `n` on. -/
def signedMaps (n : Nat) : List Map :=
  List.zipWith (fun m field => m ++ [field]) (p.inputs.drop n)
    (List.zipWith signatureField (owners.drop n) ((signatures.val.map Meaning.signature).drop n))

variable {p owners signatures}

theorem signedMaps_next {n : Nat} {m : Map} {key : Key} {sg : core_rs.signed.Signature}
    (hm : p.inputs[n]? = some m) (hk : owners[n]? = some key)
    (hs : signatures.val[n]? = some sg) :
    signedMaps p owners signatures n =
      (m ++ [signatureField key (Meaning.signature sg)]) :: signedMaps p owners signatures (n + 1) := by
  have next {α : Type} {l : List α} {a : α} (h : l[n]? = some a) : l.drop n = a :: l.drop (n + 1) := by
    obtain ⟨ lt, rfl ⟩ := List.getElem?_eq_some_iff.mp h
    exact List.drop_eq_getElem_cons lt
  have hs' : (signatures.val.map Meaning.signature)[n]? = some (Meaning.signature sg) := by simp [hs]
  simp only [signedMaps, next hm, next hk, next hs', List.zipWith_cons_cons]

theorem ready_next {n : Nat} {m : Map} {key : Key} {sg : core_rs.signed.Signature}
    (hm : p.inputs[n]? = some m) (hk : owners[n]? = some key)
    (hs : signatures.val[n]? = some sg) :
    Ready p owners signatures n ↔
      (FitsBuffer sg ∧ NoneYet m key) ∧ Ready p owners signatures (n + 1) := by
  constructor
  · exact fun r => ⟨ r n (Nat.le_refl n) sg m key hs hm hk, fun i le => r i (by omega) ⟩
  · rintro ⟨ here, r ⟩ i le sg' m' key' hs' hm' hk'
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · obtain rfl := Option.some.inj (hs.symm.trans hs')
      obtain rfl := Option.some.inj (hm.symm.trans hm')
      obtain rfl := Option.some.inj (hk.symm.trans hk')
      exact here
    · exact r i lt sg' m' key' hs' hm' hk'

theorem write_inputs_loop_spec (file : core_rs.psbt.Psbt) (w : core_rs.keys.Wallet)
    (t : Spec.Transaction) (h : IsFile file p t)
    (rows : ∀ (i : Nat) m, p.inputs[i]? = some m → ∃ input o key, t.inputs[i]? = some input ∧
      SpendsOwn (Meaning.wallet w) m input o key ∧ owners[i]? = some key)
    (count : signatures.val.length = p.inputs.length)
    (iter : core.ops.range.Range Usize) (last : iter.end.val = signatures.val.length)
    (out : Slice U8) (at' : Usize) (s : List UInt8) (written : Written out at' s) :
    core_rs.signed.write_inputs_loop iter file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs w.master w.fingerprint
      w.keys signatures out at' ⦃ r out' => out'.val.length = out.val.length ∧
        match r with
        | .Ok next => Ready p owners signatures iter.start.val ∧ Written out' next
            (s ++ (signedMaps p owners signatures iter.start.val).flatMap Map.bytes)
        | .Err _ => Ready p owners signatures iter.start.val → out.val.length <
            (s ++ (signedMaps p owners signatures iter.start.val).flatMap Map.bytes).length ⦄ := by
  unfold core_rs.signed.write_inputs_loop
  step as ⟨ o, iter', h1 ⟩
  rcases h1 with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    have h_sg := List.getElem?_eq_getElem (l := signatures.val) (i := iter.start.val) (by omega)
    have hm := List.getElem?_eq_getElem (l := p.inputs) (i := iter.start.val) (by omega)
    obtain ⟨ input, o, key, hi, own, hk ⟩ := rows _ _ hm
    rw [signedMaps_next hm hk h_sg, ready_next hm hk h_sg, List.flatMap_cons]
    step with write_input_spec file w iter.start signatures out at' p t h _ h_sg _ input o key hm hi
      own s written as ⟨ r, out1, l1, h2 ⟩
    rcases r with next | e
    · question_mark
      obtain ⟨ der, none_yet, h2 ⟩ := h2
      apply WP.spec_mono (write_inputs_loop_spec file w t h rows count iter' (by rw [he, last]) out1
        next _ h2)
      rintro ⟨ r, out2 ⟩ ⟨ l2, h3 ⟩
      rw [hs, l1] at h3
      refine ⟨ l2.trans l1, ?_ ⟩
      rcases r with next | e
      · exact ⟨ der, none_yet, h3.1, by simpa only [List.append_assoc] using h3.2 ⟩
      · exact fun _ _ ready => by simpa only [List.append_assoc] using h3 ready
    · question_mark
      refine ⟨ l1, fun der none_yet _ => ?_ ⟩
      have := h2 der none_yet
      simp only [List.length_append] at this ⊢; omega
  · simp only [WP.spec_ok, WP.uncurry'_pair, true_and]
    have none_left : signedMaps p owners signatures iter.start.val = [] := by
      simp [signedMaps, List.drop_eq_nil_of_le (show p.inputs.length ≤ iter.start.val by omega)]
    rw [none_left]
    refine ⟨ fun i le sg m key h_sg => ?_, by simpa using written ⟩
    rw [List.getElem?_eq_none (by omega)] at h_sg
    simp at h_sg
termination_by iter.end.val - iter.start.val
decreasing_by simp_all; omega

end

/-! ## The whole file -/

theorem write_spec {file : core_rs.psbt.Psbt} {w : core_rs.keys.Wallet} {bytes : List UInt8}
    {p : Psbt} {t : Spec.Transaction} {spent : List (Spec.Output × Key)}
    {ds : List Spec.Destination} (h : IsFile file p t)
    (r : Reviewable bytes (Meaning.wallet w) p t spent ds)
    (signatures : Slice core_rs.signed.Signature) (out : Slice U8) :
    let owners := spent.map (·.2)
    let ders := signatures.val.map Meaning.signature
    core_rs.signed.write file w signatures out ⦃ r out' => out'.val.length = out.val.length ∧
      match r with
      | .Ok length => (∀ s ∈ signatures.val, FitsBuffer s) ∧ p.Signable owners ders ∧
          length.val ≤ out.val.length ∧
          (Meaning.bytes out'.val).take length.val = (p.sign owners ders).bytes
      | .Err _ => (∀ s ∈ signatures.val, FitsBuffer s) → p.Signable owners ders →
          out.val.length < (p.sign owners ders).bytes.length ⦄ := by
  intro owners ders
  have maps := h.valid.inputMaps
  have rows : ∀ (i : Nat) m, p.inputs[i]? = some m → ∃ input o key, t.inputs[i]? = some input ∧
      SpendsOwn (Meaning.wallet w) m input o key ∧ owners[i]? = some key := by
    intro i m hm
    have hi := List.getElem?_eq_getElem (l := t.inputs) (i := i)
      (by rw [← maps]; exact (List.getElem?_eq_some_iff.mp hm).1)
    obtain ⟨ ⟨ o, key ⟩, at_i, own ⟩ := row_at r.spends hm hi
    exact ⟨ _, o, key, hi, own, by simp [owners, at_i] ⟩
  have keys_count : owners.length = p.inputs.length := by
    simp [owners, ← r.spends.length_eq, List.length_zip, maps]
  unfold core_rs.signed.write
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.input_count]
  have tx_count := h.transaction.input_count
  split
  · rename_i n
    simp only [WP.spec_ok, WP.uncurry'_pair, true_and]
    intro _ ready
    have := ready.oneEach
    simp only [ders, List.length_map] at this
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, Slice.length] at n
    omega
  rename_i n
  have count : signatures.val.length = p.inputs.length := by
    simp only [bne_iff_ne, ne_eq, not_not, UScalar.eq_equiv, Slice.len_val, Slice.length] at n
    omega
  -- What `Ready` says of positions is what the specification says of rows.
  have ready_iff : Ready p owners signatures 0 ↔
      (∀ s ∈ signatures.val, FitsBuffer s) ∧ p.Signable owners ders := by
    constructor
    · intro ready
      refine ⟨ fun s hs => ?_, by simp [ders, count], ?_ ⟩
      · obtain ⟨ i, lt, rfl ⟩ := List.getElem_of_mem hs
        exact (ready i (by omega) _ _ _ (List.getElem?_eq_getElem lt)
          (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))).1
      · intro row hrow
        obtain ⟨ i, lt, rfl ⟩ := List.getElem_of_mem hrow
        simp only [List.length_zip] at lt
        rw [List.getElem_zip]
        exact (ready i (by omega) _ _ _ (List.getElem?_eq_getElem (by omega))
          (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))).2
    · rintro ⟨ ders_fit, signable ⟩ i - sg m key hs hm hk
      refine ⟨ ders_fit sg (List.mem_of_getElem? hs), signable.noneYet (m, key) ?_ ⟩
      exact List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, hm, hk])
  have whole : (p.sign owners ders).bytes = Meaning.bytes file.head.val ++
      (signedMaps p owners signatures 0).flatMap Map.bytes ++ Meaning.bytes file.outputs.val := by
    rw [h.head, h.outputs]
    simp [Psbt.sign, Psbt.addToInputs, Psbt.bytes, signedMaps, ders]
  rw [whole]
  clear_value owners ders
  step with put_spec out 0#usize file.head [] ⟨ by simp, by simp ⟩ as ⟨ r1, out1, l1, w1 ⟩
  rw [List.nil_append] at w1
  rcases r1 with a1 | e
  swap
  · question_mark
    refine ⟨ l1, fun _ _ => ?_ ⟩
    simp only [List.length_append] at w1 ⊢; omega
  question_mark
  unfold core_rs.signed.write_inputs
  simp only
  step with write_inputs_loop_spec file w t h rows count
    { start := 0#usize, «end» := signatures.len } (by simp) out1 a1 _ w1 as ⟨ r2, out2, l2, w2 ⟩
  simp only [ready_iff] at w2
  rcases r2 with a2 | e
  swap
  · question_mark
    refine ⟨ l2.trans l1, fun d r => ?_ ⟩
    have := w2 ⟨ d, r ⟩
    simp only [List.length_append] at this ⊢; omega
  question_mark
  obtain ⟨ ready, w2 ⟩ := w2
  apply WP.spec_mono (put_spec out2 a2 _ _ w2)
  rintro ⟨ r3, out3 ⟩ ⟨ l3, w3 ⟩
  have len : out2.val.length = out.val.length := l2.trans l1
  refine ⟨ l3.trans len, ?_ ⟩
  rcases r3 with a3 | e
  · have le := w3.le
    exact ⟨ ready.1, ready.2, by rw [w3.1]; omega, by rw [w3.1]; exact w3.2 ⟩
  · exact fun _ _ => by rw [← len]; exact w3

/-- A signature cannot change an outpoint, sequence or lock requirement. -/
theorem signed_rows {ms ns : List Map} {ins : List Input}
    (same : List.Forall₂ (fun m n => ∀ k, 14 ≤ k → k ≤ 18 →
        Spec.V2.field n k = Spec.V2.field m k) ms ns)
    (rel : List.Forall₂ (fun m i => Spec.V2.input m = some i) ms ins)
    (init : Spec.V2.Locks) :
    List.Forall₂ (fun m i => Spec.V2.input m = some i) ns ins ∧
    ns.foldlM Spec.V2.Locks.includeInput init = ms.foldlM Spec.V2.Locks.includeInput init := by
  induction same generalizing ins init with
  | nil => exact ⟨rel, rfl⟩
  | @cons m n ms ns h _ ih =>
    cases rel with
    | cons first tail =>
      have input : Spec.V2.input n = Spec.V2.input m := by
        simp only [Spec.V2.input, Spec.V2.required, Spec.V2.optional,
          h 14 (by decide) (by decide), h 15 (by decide) (by decide), h 16 (by decide) (by decide)]
      have locks : init.includeInput n = init.includeInput m := by
        simp only [Spec.V2.Locks.includeInput, Spec.V2.limit,
          h 17 (by decide) (by decide), h 18 (by decide) (by decide)]
      refine ⟨.cons (input.trans first) (ih tail init).1, ?_⟩
      simp only [List.foldlM_cons, locks]
      exact congrArg (fun f => init.includeInput m >>= f) (funext fun s => (ih tail s).2)

/-- The signed file is a file for the same transaction. -/
theorem signed_valid {p : Psbt} {t : Spec.Transaction} (h : p.For t)
    {owners : List Key} {ders : List (List UInt8)} (keys : owners.length = p.inputs.length)
    (key_length : ∀ k ∈ owners, k.path.taproot = false → k.publicKey.length = 33) (der_length : ∀ d ∈ ders, d.length ≤ 72)
    (r : p.Signable owners ders) : (p.sign owners ders).For t := by
  have length : (p.sign owners ders).inputs.length = p.inputs.length := by
    simp [Psbt.sign, Psbt.addToInputs, keys, r.oneEach]
  have format : (p.sign owners ders).Version0 t ∨ (p.sign owners ders).Version2 t := by
    rcases h.format with zero | two
    · left
      refine ⟨zero.version, zero.transaction, zero.globalTypes, ?_, zero.outputTypes⟩
      intro m hm
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hm
      simp only [Psbt.sign, Psbt.addToInputs, List.getElem_zipWith]
      intro field hf
      rcases List.mem_append.mp hf with old | new
      · exact zero.inputTypes _ (List.getElem_mem _) field old
      obtain rfl := List.mem_singleton.mp new
      unfold signatureField
      split <;> norm_num [tapKeySig, partialSig, inPartialSig]
    · right
      obtain ⟨v, g, s, hg, hv, ni, no, hi, ho, fold, choice⟩ := two
      have same : List.Forall₂ (fun m n => ∀ k, 14 ≤ k → k ≤ 18 →
          Spec.V2.field n k = Spec.V2.field m k) p.inputs (p.sign owners ders).inputs := by
        refine List.forall₂_iff_get.mpr ⟨length.symm, fun i lt lt' k lo up => ?_⟩
        simp only [Psbt.sign, Psbt.addToInputs, List.get_eq_getElem, List.getElem_zipWith]
        have a : 19 ≠ k := by omega
        have b : 2 ≠ k := by omega
        unfold signatureField
        split <;> simp [Spec.V2.field, Map.fields, tapKeySig, partialSig, inPartialSig, a, b]
      obtain ⟨rel, eq⟩ := signed_rows same hi {}
      exact ⟨v, g, s, hg, hv, ni, no, rel, ho, eq.trans fold, choice⟩
  refine { h with inputs := ?_, inputMaps := length.trans h.inputMaps, format := format }
  intro m' hm'
  obtain ⟨ i, lt, rfl ⟩ := List.getElem_of_mem hm'
  rw [length] at lt
  have lk : i < owners.length := by omega
  have ld : i < ders.length := by have := r.oneEach; omega
  simp only [Psbt.sign, Psbt.addToInputs, List.getElem_zipWith]
  have fm := h.inputs _ (List.getElem_mem lt)
  have k33 := key_length _ (List.getElem_mem lk)
  have d72 := der_length _ (List.getElem_mem ld)
  have none_yet := r.noneYet (p.inputs[i], owners[i])
    (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, lt, lk]))
  constructor
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact fm.1 f hf
    · obtain rfl := List.mem_singleton.mp hf
      unfold signatureField
      split
      · norm_num [Pair.Fits, Pair.key, tapKeySig, compactSize, littleEndian]; omega
      · rename_i legacy
        have len := k33 (Bool.eq_false_iff.mpr legacy)
        refine ⟨ by simp [partialSig, inPartialSig], ?_, ?_ ⟩
        · rw [partialSig_key, List.length_cons, len]; norm_num
        · simp only [partialSig, List.length_append, List.length_singleton]; omega
  · rw [List.map_append, List.nodup_append]
    refine ⟨ fm.2, by simp, ?_ ⟩
    rintro a ha b hb rfl
    obtain ⟨ f, hf, e ⟩ := List.mem_map.mp ha
    simp only [List.map_cons, List.map_nil, List.mem_singleton, field_key] at hb
    exact none_yet f hf (e.trans hb)

end Proofs
