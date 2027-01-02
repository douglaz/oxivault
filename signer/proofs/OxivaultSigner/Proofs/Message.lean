import OxivaultSigner.Generated.Message
import OxivaultSigner.Proofs.Taproot
import OxivaultSigner.Proofs.Digest
import OxivaultSigner.Meaning.File
import OxivaultSigner.Spec.Message

/-! # Each message digest is for the two virtual transactions of BIP-322 -/

open Aeneas Aeneas.Std Result
open Meaning (bytes)
open Spec Spec.Message
open core_rs.message

namespace Proofs.Message

set_option maxRecDepth 2048

theorem spend_spec (m : List UInt8) (tag : Array U8 32#usize)
    (ht : bytes tag.val = commitment m) (pre body : Slice U8) (script : List UInt8)
    (hs : bytes pre.val ++ bytes body.val = scriptBytes script) :
    to_spend tag pre body ⦃ id => bytes id.val = (toSpend m script).id ⦄ := by
  unfold to_spend
  simp only [lift, Std.bind_ok]
  step as ⟨c, hc⟩
  step as ⟨h, a⟩
  step with update_hashing h _ _ a as ⟨h1, a1⟩
  step with update_hashing h1 _ _ a1 as ⟨h2, a2⟩
  step with update_hashing h2 _ _ a2 as ⟨h3, a3⟩
  step with update_hashing h3 _ _ a3 as ⟨h4, a4⟩
  step with update_hashing h4 _ _ a4 as ⟨h5, a5⟩
  step with update_hashing h5 _ _ a5 as ⟨h6, a6⟩
  step with update_hashing h6 _ _ a6 as ⟨h7, a7⟩
  step with update_hashing h7 _ _ a7 as ⟨h8, a8⟩
  step with update_hashing h8 _ _ a8 as ⟨h9, a9⟩
  step with finish_twice_spec h9 _ a9 as ⟨id, hi⟩
  rw [hi, Transaction.id]
  apply congrArg hash256
  have size : (commitment m).length = 32 := by simp [commitment, Spec.Taproot.taggedHash]
  rw [List.append_assoc _ (bytes pre.val) (bytes body.val), hs]
  simp only [toSpend, Transaction.bytes, Input.bytes, Output.bytes, List.length_cons,
    List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Array.val_to_slice, ht, List.nil_append, List.append_assoc]
  have push : scriptBytes ([0, 32] ++ commitment m) = [34, 0, 32] ++ commitment m := by
    unfold scriptBytes
    rw [List.length_append, size]
    rfl
  simp only [push, List.append_assoc]
  rfl

@[step]
theorem prevouts_spec (id : Array U8 32#usize) :
    prevouts id ⦃ d => bytes d.val = (toSign (bytes id.val)).shaPrevouts ⦄ := by
  unfold prevouts
  simp only [lift, Std.bind_ok]
  step as ⟨c, hc⟩
  step as ⟨h, a⟩
  step with update_hashing h _ _ a as ⟨h1, a1⟩
  step with update_hashing h1 _ _ a1 as ⟨h2, a2⟩
  step with finish_spec_sha h2 _ a2 as ⟨d, hd⟩
  rw [hd, Transaction.shaPrevouts]
  apply congrArg sha256
  simp only [List.nil_append, Array.val_to_slice, toSign, Input.outpoint, input, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

@[step]
theorem segwit_spec (id : Array U8 32#usize) (pkh : Array U8 20#usize) :
    segwit id pkh ⦃ d => bytes d.val =
      (toSign (bytes id.val)).digest (input (bytes id.val)) (bytes pkh.val) 0 ⦄ := by
  unfold segwit
  simp only [lift, Std.bind_ok]
  step as ⟨c, hc⟩
  step as ⟨h, a⟩
  step with update_hashing h _ _ a as ⟨h1, a1⟩
  step as ⟨p, hp⟩
  step as ⟨p', hp'⟩
  step with update_hashing h1 _ _ a1 as ⟨h2, a2⟩
  step as ⟨seq, hseq⟩
  step with update_hashing h2 _ _ a2 as ⟨h3, a3⟩
  step with update_hashing h3 _ _ a3 as ⟨h4, a4⟩
  step with update_hashing h4 _ _ a4 as ⟨h5, a5⟩
  step with update_hashing h5 _ _ a5 as ⟨h6, a6⟩
  step with update_hashing h6 _ _ a6 as ⟨h7, a7⟩
  step with update_hashing h7 _ _ a7 as ⟨h8, a8⟩
  step with update_hashing h8 _ _ a8 as ⟨h9, a9⟩
  step as ⟨out, ho⟩
  step with update_hashing h9 _ _ a9 as ⟨h10, a10⟩
  step with update_hashing h10 _ _ a10 as ⟨h11, a11⟩
  step with update_hashing h11 _ _ a11 as ⟨h12, a12⟩
  step with finish_twice_spec h12 _ a12 as ⟨d, hd⟩
  rw [hd, Transaction.digest, Transaction.digestWithCode]
  apply congrArg hash256
  simp only [Array.val_to_slice, hp', hp, hseq, ho, OUTPUT, Transaction.shaPrevouts,
    Transaction.hashPrevouts, Transaction.hashOutputs, Transaction.hashSequence, hash256,
    Input.outpoint, toSign, input, scriptCode, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.append_assoc]
  rfl

@[step]
theorem tap_spec (id : Array U8 32#usize) (script : Array U8 34#usize) :
    core_rs.message.taproot id script ⦃ d =>
      bytes d.val = tapAll (toSign (bytes id.val)) (bytes script.val) ⦄ := by
  unfold core_rs.message.taproot
  simp only [lift, Std.bind_ok]
  step as ⟨c, hc⟩
  step as ⟨s, b⟩
  step with update_hashing s _ _ b as ⟨s1, b1⟩
  step with update_hashing s1 _ _ b1 as ⟨s2, b2⟩
  step as ⟨tag, ht⟩
  step as ⟨h, a⟩
  step with update_hashing h _ _ a as ⟨h1, a1⟩
  step with update_hashing h1 _ _ a1 as ⟨h2, a2⟩
  step with update_hashing h2 _ _ a2 as ⟨h3, a3⟩
  step with update_hashing h3 _ _ a3 as ⟨h4, a4⟩
  step as ⟨p, hp⟩
  step with update_hashing h4 _ _ a4 as ⟨h5, a5⟩
  step as ⟨amt, ha⟩
  step with update_hashing h5 _ _ a5 as ⟨h6, a6⟩
  step with finish_spec_sha s2 _ b2 as ⟨scripts, hs⟩
  step with update_hashing h6 _ _ a6 as ⟨h7, a7⟩
  step as ⟨seq, hseq⟩
  step with update_hashing h7 _ _ a7 as ⟨h8, a8⟩
  step as ⟨out, ho⟩
  step with update_hashing h8 _ _ a8 as ⟨h9, a9⟩
  step with update_hashing h9 _ _ a9 as ⟨h10, a10⟩
  step with finish_spec_sha h10 _ a10 as ⟨d, hd⟩
  rw [hd, tapAll, Spec.Taproot.taggedHash]
  apply congrArg sha256
  have size : (bytes script.val).length = 34 := by simp [Meaning.bytes]
  simp only [Array.val_to_slice, ht, hp, ha, hs, hseq, ho, OUTPUT, shaScriptPubKeys,
    shaAmounts, Transaction.shaSequences, Transaction.shaOutputs, toSign, input, Output.bytes,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, scriptBytes, size,
    List.nil_append, List.append_assoc]
  rfl

end Proofs.Message

namespace Theorems

open Proofs.Message

/-- For every message and either key kind the program terminates, and returns
both the ID of the virtual funding transaction and the specified signing digest. -/
theorem message_digest (m : Slice U8) (k : core_rs.keys.WalletKey) :
    core_rs.message.message_digest m k ⦃ r =>
      bytes r.1.val = (toSpend (bytes m.val) (Meaning.key k).script).id ∧
      bytes r.2.val = Spec.Message.digest (bytes m.val) (Meaning.key k) ⦄ := by
  unfold core_rs.message.message_digest
  simp only [lift, Std.bind_ok]
  step as ⟨tag, ht⟩
  have eq : bytes tag.val = commitment (bytes m.val) := ht
  unfold Spec.Message.digest
  split
  · rename_i tap
    have script : (Meaning.key k).script = bytes k.tap_script.val := by simp [Meaning.key, tap]
    have hs : bytes (Array.make 1#usize [34#u8]).to_slice.val ++ bytes k.tap_script.to_slice.val =
        scriptBytes (Meaning.key k).script := by
      have size : (bytes k.tap_script.val).length = 34 := by simp [bytes]
      rw [script, scriptBytes, Array.val_to_slice, Array.val_to_slice, size]
      rfl
    step with spend_spec _ _ eq _ _ _ hs as ⟨id, hi⟩
    step as ⟨d, hd⟩
    refine ⟨hi, ?_⟩
    rw [hd, hi, script]
    simp [Meaning.key, Meaning.path, tap]
  · rename_i legacy
    step as ⟨pkh, hp⟩
    rw [Array.val_to_slice] at hp
    have script : (Meaning.key k).script = p2wpkh (bytes k.public_key.val) := by
      simp [Meaning.key, legacy]
    have hs : bytes (Array.make 3#usize [22#u8, 0#u8, 20#u8]).to_slice.val ++ bytes pkh.to_slice.val =
        scriptBytes (Meaning.key k).script := by
      have size : (p2wpkh (bytes k.public_key.val)).length = 22 := by simp [p2wpkh]
      rw [script, scriptBytes, size, Array.val_to_slice, Array.val_to_slice, hp]
      rfl
    step with spend_spec _ _ eq _ _ _ hs as ⟨id, hi⟩
    step as ⟨d, hd⟩
    refine ⟨hi, ?_⟩
    rw [hd, hi, hp]
    simp [Meaning.key, Meaning.path, originKey, legacy]

end Theorems
