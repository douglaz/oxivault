import OxivaultSigner.Proofs.Digest

/-! # BIP-341 with no annex or script path -/

open Aeneas Aeneas.Std Result
open core_rs (unsigned.UnsignedTransaction)

namespace Proofs

open Spec

/-! ## The parts shared by every key path signature -/

def Writing (w : core_rs.digest.SpentWriter) (coins : List Spec.Output) : Prop :=
  Hashing w.amounts (coins.flatMap fun o => littleEndian 8 o.amount) ∧
  Hashing w.scripts (coins.flatMap fun o => scriptBytes o.script)

def Committed (h : core_rs.digest.SpentHashes) (coins : List Spec.Output) : Prop :=
  Meaning.bytes h.amounts.val = shaAmounts coins ∧
  Meaning.bytes h.scripts.val = shaScriptPubKeys coins

@[step]
theorem writer_new : core_rs.digest.SpentWriter.new ⦃ w => Writing w [] ⦄ := by
  unfold core_rs.digest.SpentWriter.new
  step as ⟨ c, hc ⟩
  step as ⟨ a, ha ⟩
  step as ⟨ s, hs ⟩
  exact ⟨ha, hs⟩

theorem writer_add (w : core_rs.digest.SpentWriter) (amount : U64) (k : core_rs.keys.WalletKey)
    (coins : List Spec.Output) (before : Writing w coins) :
    core_rs.digest.SpentWriter.add w amount k ⦃ after =>
      Writing after (coins ++ [⟨amount.val, (Meaning.key k).script⟩]) ⦄ := by
  unfold core_rs.digest.SpentWriter.add
  simp only [lift, Std.bind_ok]
  step with update_hashing w.amounts _ _ before.1 as ⟨ a, ha ⟩
  rw [Array.val_to_slice, u64_bytes] at ha
  split
  · rename_i tap
    step with update_hashing w.scripts _ _ before.2 as ⟨ s, hs ⟩
    step with update_hashing s _ _ hs as ⟨ s', hs' ⟩
    have size : (Meaning.bytes k.tap_script.val).length = 34 := by simp [Meaning.bytes]
    have pre : Meaning.bytes (Array.make 1#usize [34#u8]).val = compactSize 34 := rfl
    simp only [Writing, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨ha, ?_⟩
    simpa only [Meaning.key, tap, ite_true, scriptBytes, size, Array.val_to_slice, pre,
      List.append_assoc] using hs'
  · rename_i legacy
    step with update_hashing w.scripts _ _ before.2 as ⟨ s, hs ⟩
    step as ⟨ keyHash, hk ⟩
    step with update_hashing s _ _ hs as ⟨ s', hs' ⟩
    have pre : Meaning.bytes (Array.make 3#usize [22#u8, 0#u8, 20#u8]).val =
        compactSize 22 ++ [0x00, 0x14] := rfl
    have size : (p2wpkh (Meaning.bytes k.public_key.val)).length = 22 := by simp [p2wpkh]
    simp only [Writing, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨ha, ?_⟩
    simp only [Meaning.key, legacy, Bool.false_eq_true, ite_false, scriptBytes, size]
    simpa only [Array.val_to_slice, pre, hk, scriptBytes, List.append_assoc, p2wpkh] using hs'

theorem writer_finish (w : core_rs.digest.SpentWriter) (coins : List Spec.Output)
    (before : Writing w coins) :
    core_rs.digest.SpentWriter.finish w ⦃ h => Committed h coins ⦄ := by
  unfold core_rs.digest.SpentWriter.finish
  step with finish_spec_sha w.amounts _ before.1 as ⟨ a, ha ⟩
  step with finish_spec_sha w.scripts _ before.2 as ⟨ s, hs ⟩
  exact ⟨ha, hs⟩

theorem tap_digest_spec (tx : unsigned.UnsignedTransaction) (index : U32)
    (hashes : core_rs.digest.SpentHashes) (t : Spec.Transaction) (st : Stands tx t)
    (coins : List Spec.Output) (committed : Committed hashes coins) :
    core_rs.digest.tap_digest tx index hashes ⦃ r =>
      ∃ d, r = .Ok d ∧ Meaning.bytes d.val = t.tapDigest coins index.val ⦄ := by
  unfold core_rs.digest.tap_digest
  simp only [lift, Std.bind_ok, core_rs.unsigned.UnsignedTransaction.impl.version,
    core_rs.unsigned.UnsignedTransaction.impl.lock_time,
    core_rs.unsigned.UnsignedTransaction.output_bytes]
  step as ⟨ tag, htag ⟩
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  step with update_hashing h _ _ hh as ⟨ h1, a1 ⟩
  step with update_hashing h1 _ _ a1 as ⟨ h2, a2 ⟩
  step with update_hashing h2 _ _ a2 as ⟨ h3, a3 ⟩
  step with update_hashing h3 _ _ a3 as ⟨ h4, a4 ⟩
  step with update_hashing h4 _ _ a4 as ⟨ h5, a5 ⟩
  step with hash_prevouts_spec tx t st as ⟨ r, prevouts, hr, hp ⟩
  subst hr
  question_mark
  step with update_hashing h5 _ _ a5 as ⟨ h6, a6 ⟩
  step with update_hashing h6 _ _ a6 as ⟨ h7, a7 ⟩
  step with update_hashing h7 _ _ a7 as ⟨ h8, a8 ⟩
  step with hash_sequence_spec tx t st as ⟨ r, sequences, hr, hq ⟩
  subst hr
  question_mark
  step with update_hashing h8 _ _ a8 as ⟨ h9, a9 ⟩
  step as ⟨ outputs, ho ⟩
  step with update_hashing h9 _ _ a9 as ⟨ h10, a10 ⟩
  step with update_hashing h10 _ _ a10 as ⟨ h11, a11 ⟩
  step with update_hashing h11 _ _ a11 as ⟨ h12, a12 ⟩
  step with finish_spec_sha h12 _ a12 as ⟨ d, hd ⟩
  refine ⟨d, rfl, ?_⟩
  rw [hd, Transaction.tapDigest, Spec.Taproot.taggedHash]
  refine congrArg sha256 ?_
  have epoch : Meaning.bytes (Array.repeat 2#usize 0#u8).val = [0, 0] := rfl
  have spend : Meaning.bytes (Array.make 1#usize [0#u8]).val = [0] := rfl
  have tagBytes : Meaning.bytes (Array.make 10#usize [84#u8, 97#u8, 112#u8, 83#u8, 105#u8,
      103#u8, 104#u8, 97#u8, 115#u8, 104#u8]).val =
      "TapSighash".toList.map (fun c => UInt8.ofNat c.toNat) := rfl
  simp only [Transaction.sigMsg, Array.val_to_slice, htag, tagBytes, epoch, spend, u32_bytes,
    hp, hq, committed.1, committed.2, ho, st.outputs, st.version, st.lock_time,
    Transaction.shaOutputs, List.nil_append, List.append_assoc]
  rfl

end Proofs
