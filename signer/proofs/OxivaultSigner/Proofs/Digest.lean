import OxivaultSigner.Proofs.Unsigned
import OxivaultSigner.Spec.Digest

/-! # The digests of BIP-143 and BIP-341 -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal hash.Hasher unsigned.UnsignedTransaction)

namespace Proofs

open Spec

theorem u32_bytes (x : U32) :
    Meaning.bytes (core.num.U32.to_le_bytes x).val = littleEndian 4 x.val := by
  rw [← UScalar.bv_toNat, ← toLE 4 rfl, Meaning.bytes]
  simp [core.num.U32.to_le_bytes, Meaning.byte, Function.comp_def]

theorem u64_bytes (x : U64) :
    Meaning.bytes (core.num.U64.to_le_bytes x).val = littleEndian 8 x.val := by
  rw [← UScalar.bv_toNat, ← toLE 8 rfl, Meaning.bytes]
  simp [core.num.U64.to_le_bytes, Meaning.byte, Function.comp_def]

/-- One more input after the first `n`. -/
theorem flatMap_next {α : Type} (write : α → List UInt8) {l : List α} {n : Nat} {a : α}
    (h : l[n]? = some a) : (l.take (n + 1)).flatMap write = (l.take n).flatMap write ++ write a := by
  rw [List.take_add_one, h]; simp

theorem hash_prevouts_loop_spec (tx : unsigned.UnsignedTransaction) (t : Spec.Transaction)
    (st : Stands tx t) (iter : core.ops.range.Range Usize) (h : hash.Hasher core_rs.sha256.Sha256 64#usize)
    (e : iter.end = tx.input_count) (le : iter.start.val ≤ t.inputs.length)
    (before : Hashing h ((t.inputs.take iter.start.val).flatMap Input.outpoint)) :
    core_rs.digest.hash_prevouts_loop iter tx.version tx.input_count tx.inputs tx.output_count
      tx.outputs tx.lock_time tx.maps h ⦃ r => ∃ d, r = .Ok d ∧ Meaning.bytes d.val = t.shaPrevouts ⦄ := by
  unfold core_rs.digest.hash_prevouts_loop
  have count := st.input_count
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with input_spec tx iter.start t st as ⟨ r, hr ⟩
    rcases r with input | err
    swap
    · exfalso; rw [e] at hlt; omega
    question_mark
    simp only [lift, Std.bind_ok]
    step with update_hashing h _ _ before as ⟨ h1, h_h1 ⟩
    step with update_hashing h1 _ _ h_h1 as ⟨ h2, h_h2 ⟩
    refine hash_prevouts_loop_spec tx t st iter' h2 (he.trans e) (by rw [e] at hlt; omega) ?_
    rw [hs, flatMap_next _ hr]
    simpa [u32_bytes, Input.outpoint, Meaning.input, Array.val_to_slice] using h_h2
  · simp only
    step with finish_spec_sha h _ before as ⟨ d, hd ⟩
    have : t.inputs.length ≤ iter.start.val := by rw [e] at hge; omega
    rw [List.take_of_length_le this] at hd
    exact ⟨ d, rfl, hd ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem hash_sequence_loop_spec (tx : unsigned.UnsignedTransaction) (t : Spec.Transaction)
    (st : Stands tx t) (iter : core.ops.range.Range Usize) (h : hash.Hasher core_rs.sha256.Sha256 64#usize)
    (e : iter.end = tx.input_count) (le : iter.start.val ≤ t.inputs.length)
    (before : Hashing h ((t.inputs.take iter.start.val).flatMap fun i => littleEndian 4 i.sequence)) :
    core_rs.digest.hash_sequence_loop iter tx.version tx.input_count tx.inputs tx.output_count
      tx.outputs tx.lock_time tx.maps h ⦃ r => ∃ d, r = .Ok d ∧ Meaning.bytes d.val = t.shaSequences ⦄ := by
  unfold core_rs.digest.hash_sequence_loop
  have count := st.input_count
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with input_spec tx iter.start t st as ⟨ r, hr ⟩
    rcases r with input | err
    swap
    · exfalso; rw [e] at hlt; omega
    question_mark
    simp only [lift, Std.bind_ok]
    step with update_hashing h _ _ before as ⟨ h1, h_h1 ⟩
    refine hash_sequence_loop_spec tx t st iter' h1 (he.trans e) (by rw [e] at hlt; omega) ?_
    rw [hs, flatMap_next _ hr]
    simpa [u32_bytes, Meaning.input] using h_h1
  · simp only
    step with finish_spec_sha h _ before as ⟨ d, hd ⟩
    have : t.inputs.length ≤ iter.start.val := by rw [e] at hge; omega
    rw [List.take_of_length_le this] at hd
    exact ⟨ d, rfl, hd ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem u16_bytes (x : U16) :
    Meaning.bytes (core.num.U16.to_le_bytes x).val = littleEndian 2 x.val := by
  rw [← UScalar.bv_toNat, ← toLE 2 rfl, Meaning.bytes]
  simp [core.num.U16.to_le_bytes, Meaning.byte, Function.comp_def]

theorem hash_length_spec (h : hash.Hasher core_rs.sha256.Sha256 64#usize) (n : U64)
    (bs : List UInt8) (before : Hashing h bs) :
    core_rs.digest.hash_length h n ⦃ after => Hashing after (bs ++ compactSize n.val) ⦄ := by
  unfold core_rs.digest.hash_length
  split
  · have small : n.val < 253 := by scalar_tac
    step with UScalar.cast_inBounds_spec as ⟨x, hx⟩
    simp only [lift, Std.bind_ok]
    apply WP.spec_mono (update_hashing h _ _ before)
    intro h1 hh
    have b : Meaning.byte x = UInt8.ofNat (n.val % 256) := by
      apply UInt8.toNat_inj.mp
      change x.val = _
      rw [hx]; simp [Nat.mod_eq_of_lt (show n.val < 256 by omega)]
    simpa [Array.val_to_slice, Array.make_val, Meaning.bytes, b, compactSize, small,
      littleEndian] using hh
  have big : ¬ n.val < 253 := by scalar_tac
  split
  · have small : n.val < 2 ^ 16 := by scalar_tac
    simp only [lift, Std.bind_ok]
    step with update_hashing h _ _ before as ⟨h1, hh⟩
    have hx : (UScalar.cast .U16 n).val = n.val := by scalar_tac
    have marker : Meaning.bytes (Array.make 1#usize [253#u8]).val = [0xfd] := rfl
    apply WP.spec_mono (update_hashing h1 _ _ hh)
    intro h2 hh2
    simpa only [Array.val_to_slice, marker, u16_bytes, hx, List.append_assoc, List.singleton_append, ite_false, ite_true, compactSize, big, small] using hh2
  have big2 : ¬ n.val < 2 ^ 16 := by scalar_tac
  split
  · have small : n.val < 2 ^ 32 := by scalar_tac
    simp only [lift, Std.bind_ok]
    step with update_hashing h _ _ before as ⟨h1, hh⟩
    have hx : (UScalar.cast .U32 n).val = n.val := by scalar_tac
    have marker : Meaning.bytes (Array.make 1#usize [254#u8]).val = [0xfe] := rfl
    apply WP.spec_mono (update_hashing h1 _ _ hh)
    intro h2 hh2
    simpa only [Array.val_to_slice, marker, u32_bytes, hx, List.append_assoc, List.singleton_append, ite_false, ite_true, compactSize, big, big2, small] using hh2
  have big4 : ¬ n.val < 2 ^ 32 := by scalar_tac
  simp only [lift, Std.bind_ok]
  step with update_hashing h _ _ before as ⟨h1, hh⟩
  have marker : Meaning.bytes (Array.make 1#usize [255#u8]).val = [0xff] := rfl
  apply WP.spec_mono (update_hashing h1 _ _ hh)
  intro h2 hh2
  simpa only [Array.val_to_slice, marker, u64_bytes, List.append_assoc, List.singleton_append, ite_false, ite_true, compactSize, big, big2, big4] using hh2

theorem hash_outputs_loop_spec (tx : unsigned.UnsignedTransaction) (t : Spec.Transaction)
    (st : Stands tx t) (iter : core.ops.range.Range Usize) (h : hash.Hasher core_rs.sha256.Sha256 64#usize)
    (e : iter.end = tx.output_count) (le : iter.start.val ≤ t.outputs.length)
    (before : Hashing h ((t.outputs.take iter.start.val).flatMap Output.bytes)) :
    core_rs.digest.hash_outputs_loop iter tx.version tx.input_count tx.inputs tx.output_count
      tx.outputs tx.lock_time tx.maps h ⦃ r => ∃ d, r = .Ok d ∧ Meaning.bytes d.val = t.shaOutputs ⦄ := by
  unfold core_rs.digest.hash_outputs_loop
  have count := st.output_count
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with output_spec tx iter.start t st as ⟨ r, hr ⟩
    rcases r with output | err
    swap
    · exfalso; rw [e] at hlt; omega
    question_mark
    simp only [lift, Std.bind_ok]
    step with update_hashing h _ _ before as ⟨ h1, h_h1 ⟩
    have hn : (UScalar.cast .U64 output.script.len).val = output.script.val.length := by
      have := usize_fits_u64 output.script.len
      scalar_tac
    step with hash_length_spec h1 _ _ h_h1 as ⟨h2, h_h2⟩
    step with update_hashing h2 _ _ h_h2 as ⟨h3, h_h3⟩
    refine hash_outputs_loop_spec tx t st iter' h3 (he.trans e) (by rw [e] at hlt; omega) ?_
    rw [hs, flatMap_next _ hr]
    simpa [u64_bytes, Meaning.output, Output.bytes, scriptBytes, hn, bytes_length,
      Array.val_to_slice, List.append_assoc] using h_h3
  · simp only
    step with finish_spec_sha h _ before as ⟨ d, hd ⟩
    have : t.outputs.length ≤ iter.start.val := by rw [e] at hge; omega
    rw [List.take_of_length_le this] at hd
    exact ⟨ d, rfl, hd ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem hash_prevouts_spec (tx : unsigned.UnsignedTransaction) (t : Spec.Transaction)
    (st : Stands tx t) : core_rs.digest.hash_prevouts tx ⦃ r =>
      ∃ d, r = .Ok d ∧ Meaning.bytes d.val = t.shaPrevouts ⦄ := by
  unfold core_rs.digest.hash_prevouts
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  simp only [core_rs.unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  exact hash_prevouts_loop_spec tx t st { start := 0#usize, «end» := tx.input_count } h rfl
    (by simp) (by simpa using hh)

@[step]
theorem hash_sequence_spec (tx : unsigned.UnsignedTransaction) (t : Spec.Transaction)
    (st : Stands tx t) : core_rs.digest.hash_sequence tx ⦃ r =>
      ∃ d, r = .Ok d ∧ Meaning.bytes d.val = t.shaSequences ⦄ := by
  unfold core_rs.digest.hash_sequence
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  simp only [core_rs.unsigned.UnsignedTransaction.impl.input_count, Std.bind_ok]
  exact hash_sequence_loop_spec tx t st { start := 0#usize, «end» := tx.input_count } h rfl
    (by simp) (by simpa using hh)

@[step]
theorem hash_outputs_spec (tx : unsigned.UnsignedTransaction) (t : Spec.Transaction)
    (st : Stands tx t) : core_rs.digest.hash_outputs tx ⦃ r =>
      ∃ d, r = .Ok d ∧ Meaning.bytes d.val = t.shaOutputs ⦄ := by
  unfold core_rs.digest.hash_outputs
  split
  swap
  · rename_i raw
    have eq := st.outputs
    rw [Rows, if_neg raw] at eq
    step as ⟨d, hd⟩
    exact ⟨d, rfl, by rw [hd, eq]; rfl⟩
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  simp only [core_rs.unsigned.UnsignedTransaction.impl.output_count, Std.bind_ok]
  exact hash_outputs_loop_spec tx t st { start := 0#usize, «end» := tx.output_count } h rfl
    (by simp) (by simpa using hh)

@[step]
theorem digest_with_code_spec (tx : unsigned.UnsignedTransaction) (i : Usize)
    (first middle suffix : Slice U8)
    (amount : U64) (t : Spec.Transaction) (st : Stands tx t) :
    core_rs.digest.digest_with_code tx i (first, middle, suffix) amount ⦃ r =>
      match r with
      | .Ok d => ∃ input, t.inputs[i.val]? = some input ∧
          Meaning.bytes d.val = t.digestWithCode input (Meaning.bytes first.val ++ Meaning.bytes middle.val ++ Meaning.bytes suffix.val) amount.val
      | .Err _ => t.inputs.length ≤ i.val ⦄ := by
  unfold core_rs.digest.digest_with_code
  step as ⟨ r, hr ⟩
  rcases r with input | e
  swap
  · question_mark; exact hr
  question_mark
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  simp only [lift, Std.bind_ok, core_rs.unsigned.UnsignedTransaction.impl.version,
    core_rs.unsigned.UnsignedTransaction.impl.lock_time]
  step with update_hashing h _ _ hh as ⟨ h1, h_h1 ⟩
  step as ⟨ r, prevouts, hr1, h_prevouts ⟩
  subst hr1
  question_mark
  step as ⟨ prevHash, hp ⟩
  step with update_hashing h1 _ _ h_h1 as ⟨ h2, h_h2 ⟩
  step as ⟨ r, sequence, hr2, h_sequence ⟩
  subst hr2
  question_mark
  step as ⟨ seqHash, hq ⟩
  step with update_hashing h2 _ _ h_h2 as ⟨ h3, h_h3 ⟩
  step with update_hashing h3 _ _ h_h3 as ⟨ h4, h_h4 ⟩
  step with update_hashing h4 _ _ h_h4 as ⟨ h5, h_h5 ⟩
  step with update_hashing h5 _ _ h_h5 as ⟨ h6, h_h6 ⟩
  step with update_hashing h6 _ _ h_h6 as ⟨ h7, h_h7 ⟩
  step with update_hashing h7 _ _ h_h7 as ⟨ h8, h_h8 ⟩
  step with update_hashing h8 _ _ h_h8 as ⟨ h9, h_h9 ⟩
  step with update_hashing h9 _ _ h_h9 as ⟨ h10, h_h10 ⟩
  step with hash_outputs_spec tx t st as ⟨r, outputs, hrout, h_outputs⟩
  subst hrout
  question_mark
  step as ⟨outputsHash, oh⟩
  step with update_hashing h10 _ _ h_h10 as ⟨ h11, h_h11 ⟩
  step with update_hashing h11 _ _ h_h11 as ⟨ h12, h_h12 ⟩
  step with update_hashing h12 _ _ h_h12 as ⟨ h13, h_h13 ⟩
  step with finish_twice_spec h13 _ h_h13 as ⟨ d, hd ⟩
  refine ⟨ _, hr, ?_ ⟩
  rw [hd, Transaction.digestWithCode]
  refine congrArg hash256 ?_
  have all : (core_rs.digest.SIGHASH_ALL).val = sighashAll := by
    simp [core_rs.digest.SIGHASH_ALL, sighashAll]
  simp only [u32_bytes, u64_bytes, all, Array.val_to_slice, hp, hq, h_prevouts, h_sequence,
    oh, h_outputs, Transaction.shaOutputs, st.version, st.lock_time, List.nil_append, List.append_assoc,
    Transaction.hashOutputs, Transaction.hashPrevouts, Transaction.hashSequence,
    Transaction.shaPrevouts, Transaction.shaSequences, hash256, Input.outpoint, Meaning.input]

@[step]
theorem digest_spec (tx : unsigned.UnsignedTransaction) (i : Usize) (key_hash : Slice U8)
    (amount : U64) (t : Spec.Transaction) (st : Stands tx t) :
    core_rs.digest.digest tx i key_hash amount ⦃ r =>
      match r with
      | .Ok d => ∃ input, t.inputs[i.val]? = some input ∧
          Meaning.bytes d.val = t.digest input (Meaning.bytes key_hash.val) amount.val
      | .Err _ => t.inputs.length ≤ i.val ⦄ := by
  unfold core_rs.digest.digest
  simp only [lift, Std.bind_ok]
  apply WP.spec_mono (digest_with_code_spec tx i _ key_hash _ amount t st)
  rintro (d | e) h
  · obtain ⟨input, at_i, bytes⟩ := h
    refine ⟨input, at_i, ?_⟩
    rw [bytes, Transaction.digest]
    rfl
  · exact h

@[step]
theorem witness_digest_spec (tx : unsigned.UnsignedTransaction) (i : Usize) (script : Slice U8)
    (amount : U64) (t : Spec.Transaction) (st : Stands tx t) (fits : script.val.length ≤ 252) :
    core_rs.digest.witness_digest tx i script amount ⦃ r =>
      match r with
      | .Ok d => ∃ input, t.inputs[i.val]? = some input ∧
          Meaning.bytes d.val = t.witnessDigest input (Meaning.bytes script.val) amount.val
      | .Err _ => t.inputs.length ≤ i.val ⦄ := by
  have short : ¬ script.len > 252#usize := by scalar_tac
  simp only [core_rs.digest.witness_digest, short, if_false, lift, Std.bind_ok]
  have byte_eq : Meaning.byte (UScalar.cast .U8 script.len) = UInt8.ofNat script.val.length := by
    apply UInt8.toNat_inj.mp
    change (UScalar.cast .U8 script.len).val = (UInt8.ofNat script.val.length).toNat
    rw [UScalar.cast_val_eq]
    rfl
  have empty : Meaning.bytes (Std.Array.empty U8).val = [] := rfl
  apply WP.spec_mono (digest_with_code_spec tx i _ script _ amount t st)
  rintro (d | e) answer
  · obtain ⟨input, at_i, bytes⟩ := answer
    refine ⟨input, at_i, ?_⟩
    rw [bytes, Transaction.witnessDigest]
    apply congrArg (fun code => t.digestWithCode input code amount.val)
    simp only [Array.val_to_slice, Array.make_val, empty, List.append_nil]
    change Meaning.byte (UScalar.cast .U8 script.len) :: Meaning.bytes script.val =
      UInt8.ofNat (Meaning.bytes script.val).length :: Meaning.bytes script.val
    rw [byte_eq, bytes_length]
  · exact answer

end Proofs
