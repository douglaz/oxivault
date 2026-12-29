import OxivaultSigner.Proofs.SharedFile
import OxivaultSigner.Proofs.SharedReview

/-! # Public accessors of a descriptor, approved list and signing request -/

open Aeneas Aeneas.Std Result core_rs shared_wallet shared_review
open core.result.Result (Ok Err)
open Spec.Shared Meaning.Shared

namespace Proofs.Shared

theorem shared_accessors (d : descriptor.Descriptor) (signer : descriptor.DescriptorSigner)
    (key : descriptor.ExtendedPublicKey) (wallet : SharedWallet) (list : WalletSession)
    (payment : SharedPaymentSession) (request : SharedSigningRequest) :
    descriptor.DescriptorSigner.Insts.CoreCloneClone.clone signer = ok signer ∧
    descriptor.ExtendedPublicKey.Insts.CoreCloneClone.clone key = ok key ∧
    descriptor.Descriptor.threshold d = ok (d.required, d.count) ∧
    SharedWallet.threshold wallet = ok (wallet.descriptor.required, wallet.descriptor.count) ∧
    SharedWallet.impl.account wallet = ok wallet.account ∧
    WalletSession.impl.position list = ok list.position ∧
    SharedPaymentSession.impl.position payment = ok payment.position ∧
    SharedPaymentSession.page_count payment = ok payment.count ∧
    SharedSigningRequest.input_count request = ok request.review.facts.file.transaction.input_count := by
  simp [SharedSigningRequest.input_count, psbt.Psbt.impl.transaction,
    unsigned.UnsignedTransaction.impl.input_count, descriptor.DescriptorSigner.Insts.CoreCloneClone.clone,
    descriptor.ExtendedPublicKey.Insts.CoreCloneClone.clone, SharedWallet.threshold,
    descriptor.Descriptor.threshold, SharedWallet.impl.account, WalletSession.impl.position,
    SharedPaymentSession.impl.position, SharedPaymentSession.page_count]

theorem descriptor_child {C : Type} {inst : curve.Curve C} {c : C}
    (laws : Meaning.CurveLaws inst c) (d : descriptor.Descriptor) (w : Wallet) (h : Represents d w)
    (i : Usize) (change : Bool) (idx : U32) :
    descriptor.Descriptor.public_child inst d c i change idx ⦃ r =>
      let expected := w.signers[i.val]?.bind fun s => childAt s.key change idx.val
      match r with
      | Ok point => expected.map (·.point) = some (Meaning.bytes point.val)
      | Err _ => expected = none ⦄ := by
  have count := h.count
  have few := h.valid.2.2.1
  unfold descriptor.Descriptor.public_child
  split
  · simp [List.getElem?_eq_none (by scalar_tac : w.signers.length ≤ i.val)]
  have lt : i.val < w.signers.length := by scalar_tac
  have max : descriptor.MAX_SIGNERS.val = 5 := by simp [descriptor.MAX_SIGNERS]
  split
  · scalar_tac
  have atI := List.getElem?_eq_getElem lt
  obtain ⟨k, _, _, named, _, pt, chain, _⟩ := h.entry i _ atI
  step as ⟨stored, eq⟩
  rw [List.getElem?_eq_getElem (by simp; omega)] at named
  have same : stored = k := eq.trans (Option.some.inj named)
  rw [same]
  simp only [lift, Std.bind_ok, atI, Option.bind_some, childAt]
  step with public_child_spec laws k.key (UScalar.cast_fromBool .U32 change) as ⟨r, first⟩
  have branch : (UScalar.cast_fromBool .U32 change).val = if change then 1 else 0 := by
    cases change <;> simp [UScalar.cast_fromBool_val_eq]
  have parent : publicChild k.key = ⟨w.signers[i.val].key.point, w.signers[i.val].key.chain⟩ := by
    simp [publicChild, pt, chain]
  rw [parent, branch] at first
  rcases r with b | e
  swap
  · question_mark; simp [first]
  question_mark
  step with public_child_spec laws b idx as ⟨r, second⟩
  rcases r with child | e <;> question_mark <;> simp [first, second]
  rfl

theorem request_digest (request : SharedSigningRequest) {p t inputs}
    (slots : Slots request.review.facts.file request.review.facts.wallet.keys
      p t inputs request.review.account.val) (i : Usize) :
    SharedSigningRequest.to_sign request i ⦃ r => match r with
      | Ok item => ∃ input spent, t.inputs[i.val]? = some input ∧ inputs[i.val]? = some spent ∧
          Meaning.bytes item.digest.val = signedDigest t input spent
      | Err _ => True ⦄ := by
  unfold SharedSigningRequest.to_sign
  have file := slots.encoded
  by_cases lt : i.val < p.inputs.length
  · obtain ⟨m, input, output, script, k, _, _, _, hm, hi, hk, hs, _, short, spend⟩ := slots.row i.val lt
    apply WP.spec_mono (shared_to_sign_spec _ _ i p t file m input hm hi script spend.2.2.2.1
      (by omega) k hk)
    rintro (_ | _) result
    · obtain ⟨_, spent, funded, eq⟩ := result
      obtain rfl := funding_unique funded spend.1
      exact ⟨_, _, hi, hs, eq⟩
    · trivial
  unfold shared_to_sign shared_funding
  step with input_map_spec _ i p t file as ⟨r, map⟩
  rcases r with a | e
  · obtain ⟨_, _, atMap, _⟩ := map
    simp [List.getElem?_eq_none (by omega : p.inputs.length ≤ i.val)] at atMap
  · question_mark

end Proofs.Shared
