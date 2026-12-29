import OxivaultSigner.Generated.SharedReview
import OxivaultSigner.Proofs.Der
import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Proofs.Equal
import OxivaultSigner.Spec.Shared

/-! # Shared wallet descriptor keys -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs
open Spec
open Meaning (CurveLaws number)

namespace Proofs.Shared

def publicChild (key : descriptor.ExtendedPublicKey) : Spec.Shared.PublicChild :=
  ⟨Meaning.bytes key.point.val, Meaning.bytes key.chain.val⟩

@[step]
theorem public_child_spec {C : Type} {inst : curve.Curve C} {c : C}
    (laws : CurveLaws inst c) (key : descriptor.ExtendedPublicKey) (i : U32) :
    descriptor.ExtendedPublicKey.child inst key c i ⦃ answer =>
      match answer with
      | Ok child => Spec.Shared.ckdPub (publicChild key) i.val = some (publicChild child)
      | Err _ => Spec.Shared.ckdPub (publicChild key) i.val = none ⦄ := by
  unfold descriptor.ExtendedPublicKey.child
  simp only [derive.HARDENED]
  split
  · rename_i hardened
    have hi : 2 ^ 31 ≤ i.val := by simpa using hardened
    simp only [Spec.Shared.ckdPub, hi, if_true, WP.spec_ok]
  · rename_i normal
    have hi : ¬ 2 ^ 31 ≤ i.val := by simpa using normal
    simp only [lift, Std.bind_ok]
    step as ⟨ h0, k0 ⟩
    step with hmac_update_spec h0 _ _ _ k0 as ⟨ h1, k1 ⟩
    step with hmac_update_spec h1 _ _ _ k1 as ⟨ h2, k2 ⟩
    step with hmac_finish_spec h2 _ _ k2 as ⟨ I, hI ⟩
    step as ⟨ left, right, h_left, h_right ⟩
    step with laws.tweak_public key.point left as ⟨ result, same ⟩
    simp only [Array.val_to_slice, Derive.be_u32, List.nil_append] at hI
    rw [hI] at h_left h_right
    simp only [number, h_left] at same
    simp only [Spec.Shared.ckdPub, hi, if_false, publicChild, WP.spec_ok]
    rw [← same]
    cases result <;> simp [h_right]

private def Different (point : Array U8 33#usize) (keys : List descriptor.DescriptorSigner) :
    core.result.Result Unit refusal.Refusal → Prop
  | Ok _ => ∀ signer ∈ keys, Meaning.bytes signer.key.point.val ≠ Meaning.bytes point.val
  | Err _ => ∃ signer ∈ keys, Meaning.bytes signer.key.point.val = Meaning.bytes point.val

private theorem distinct_loop_spec (iter : core.slice.iter.Iter descriptor.DescriptorSigner)
    (point : Array U8 33#usize) :
    descriptor.distinct_from_loop iter point ⦃ r =>
      Different point (iter.slice.val.drop iter.i) r ⦄ := by
  unfold descriptor.distinct_from_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ more, rfl, h1, h2 ⟩ | ⟨ done, rfl ⟩
  · rw [List.drop_eq_getElem_cons more]
    step as ⟨ b, equal ⟩
    split
    · rename_i yes
      simp only [WP.spec_ok, Different]
      exact ⟨ _, List.mem_cons_self, equal.mp yes ⟩
    · rename_i no
      apply WP.spec_mono (distinct_loop_spec iter' point)
      rw [h1, h2]
      rintro (_ | _) h
      · intro signer mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact fun same => no (equal.mpr same)
        · exact h signer mem
      · obtain ⟨ signer, mem, same ⟩ := h
        exact ⟨ signer, List.mem_cons_of_mem _ mem, same ⟩
  · simp [Different, List.drop_eq_nil_of_le (show iter.slice.val.length ≤ iter.i by omega)]
termination_by iter.slice.val.length - iter.i
decreasing_by simp_all; omega

@[step]
theorem distinct_from_spec (keys : Slice descriptor.DescriptorSigner) (point : Array U8 33#usize) :
    descriptor.distinct_from keys point ⦃ r =>
      match r with
      | Ok _ => ∀ signer ∈ keys.val, Meaning.bytes signer.key.point.val ≠ Meaning.bytes point.val
      | Err _ => ∃ signer ∈ keys.val, Meaning.bytes signer.key.point.val = Meaning.bytes point.val ⦄ := by
  unfold descriptor.distinct_from
  step as ⟨ iter, h1, h2 ⟩
  simpa [h1, h2, Different] using distinct_loop_spec iter point


/-- All four private steps are the BIP-48 account path. -/
theorem shared_account_spec {C : Type} {inst : curve.Curve C} {c : C}
    (laws : CurveLaws inst c) (master : derive.Master) (account : U32)
    (valid : Derive.Valid master.key) :
    derive.Master.shared_account inst master c account ⦃ answer =>
      match answer with
      | Ok key => account.val < 2 ^ 31 ∧ Derive.Valid key ∧
          Bip32.derive (Meaning.privateKey master.key) (Spec.Shared.accountPath account.val) =
            some (Meaning.privateKey key)
      | Err _ => 2 ^ 31 ≤ account.val ∨
          Bip32.derive (Meaning.privateKey master.key) (Spec.Shared.accountPath account.val) = none ⦄ := by
  unfold derive.Master.shared_account
  simp only [derive.HARDENED]
  split
  · rename_i large
    simp only [WP.spec_ok]
    exact Or.inl (by simpa using large)
  rename_i small
  have small : account.val < 2 ^ 31 := by simpa using small
  step as ⟨ n1, b1 ⟩
  have eq1 : n1.val = 2 ^ 31 + 48 := by rw [b1]; rfl
  step with Derive.child_spec laws master.key valid n1 as ⟨ r1, k1 ⟩
  rw [eq1] at k1
  rcases r1 with key1 | e
  swap
  · question_mark
    exact Or.inr (by simp only [Bip32.derive, Spec.Shared.accountPath, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, Option.bind_none, k1])
  question_mark
  obtain ⟨ v1, k1 ⟩ := k1
  step as ⟨ n2, b2 ⟩
  have eq2 : n2.val = 2 ^ 31 + 1 := by rw [b2]; rfl
  step with Derive.child_spec laws key1 v1 n2 as ⟨ r2, k2 ⟩
  rw [eq2] at k2
  rcases r2 with key2 | e
  swap
  · question_mark
    exact Or.inr (by simp only [Bip32.derive, Spec.Shared.accountPath, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, Option.bind_none, k1, k2])
  question_mark
  obtain ⟨ v2, k2 ⟩ := k2
  step as ⟨ n3, b3 ⟩
  have eq3 : n3.val = 2 ^ 31 + account.val := by rw [b3]; rfl
  step with Derive.child_spec laws key2 v2 n3 as ⟨ r3, k3 ⟩
  rw [eq3] at k3
  rcases r3 with key3 | e
  swap
  · question_mark
    exact Or.inr (by simp only [Bip32.derive, Spec.Shared.accountPath, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, Option.bind_none, k1, k2, k3])
  question_mark
  obtain ⟨ v3, k3 ⟩ := k3
  step as ⟨ n4, b4 ⟩
  have eq4 : n4.val = 2 ^ 31 + 2 := by rw [b4]; rfl
  step with Derive.child_spec laws key3 v3 n4 as ⟨ r4, k4 ⟩
  rw [eq4] at k4
  rcases r4 with key4 | e
  · exact ⟨small, k4.1, by simp only [Bip32.derive, Spec.Shared.accountPath, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, k1, k2, k3, k4.2] <;> rfl⟩
  · exact Or.inr (by simp only [Bip32.derive, Spec.Shared.accountPath, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, Option.bind_none, k1, k2, k3, k4])

theorem witness_program_spec (script : shared_script.WitnessScript)
    (size : script.length.val ≤ 173) :
    shared_script.WitnessScript.program script ⦃ result =>
      Meaning.bytes result.val = Spec.Shared.program (Meaning.bytes (script.bytes.val.take script.length.val)) ⦄ := by
  unfold shared_script.WitnessScript.program shared_script.WitnessScript.impl.bytes
  step as ⟨ first, h1 ⟩
  step as ⟨ dst, back, hd, hd', hb ⟩
  step as ⟨ src, hs ⟩
  step as ⟨ digest, hh ⟩
  simp only [lift, Std.bind_ok]
  rw [Derive.copy_whole _ _ _ (by scalar_tac)]
  simp only [Std.bind_ok, WP.spec_ok, hb, h1]
  simp only [Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero] at hs
  rw [Spec.Shared.program, ← hs, ← hh, Array.val_to_slice, Array.set_val_eq, Array.repeat_val]
  have len : digest.val.length = 32 := by simp
  simp [List.setSlice!, List.replicate, len, Meaning.bytes]
  exact ⟨rfl, rfl⟩

/-- The only transition to a wallet approval is the final approval key. -/
theorem wallet_approval_only_last (s : shared_wallet.WalletSession) (key : session.Key)
    (count : Usize) (pages : shared_wallet.WalletSession.page_count s = ok count)
    (inside : s.position.val < count.val) :
    shared_wallet.WalletSession.press s key ⦃ answer =>
      match answer with
      | .Approved wallet => key = .Approve ∧ s.position.val + 1 = count.val ∧ wallet = s.wallet
      | _ => True ⦄ := by
  unfold shared_wallet.WalletSession.press
  cases key
  · simp only
    step as ⟨ next, h ⟩
    rw [pages]
    simp only [Std.bind_ok]
    split <;> simp
  · simp only
    split
    · step as ⟨ previous, _ ⟩
    · simp
  · simp only
    step as ⟨ next, h ⟩
    rw [pages]
    simp only [Std.bind_ok]
    split
    · rename_i final
      simp only [WP.spec_ok, true_and, and_true]
      simpa [← h] using congrArg UScalar.val final
    · simp
  · simp

theorem payment_approval_only_last (s : shared_review.SharedPaymentSession) (key : session.Key)
    (inside : s.position.val < s.count.val) :
    shared_review.SharedPaymentSession.press s key ⦃ answer =>
      match answer with
      | .Approved request =>
          key = .Approve ∧ s.position.val + 1 = s.count.val ∧ request.review = s.review
      | _ => True ⦄ := by
  unfold shared_review.SharedPaymentSession.press
  cases key
  · simp only
    step as ⟨ next, _ ⟩
    split <;> simp
  · simp only
    split
    · step as ⟨ previous, _ ⟩
    · simp
  · simp only
    step as ⟨ next, h ⟩
    split
    · rename_i final
      simp only [WP.spec_ok, and_true]
      simpa [← h] using congrArg UScalar.val final
    · simp
  · simp

/-- The ECDSA signature is checked against the public child from the reviewed script, and the
private child used for signing had to serialize to that same public key. -/
theorem checked_shared_signature {C : Type} {inst : curve.Curve C} {c : C}
    (laws : CurveLaws inst c) (branches : Array derive.PrivateKey 2#usize) (item : review.ToSign)
    (valid : ∀ key ∈ branches.val, Derive.Valid key) :
    shared_review.sign_one inst c branches item ⦃ answer =>
      match answer with
      | Ok signature => ∃ (parent child : derive.PrivateKey) (raw : Array U8 64#usize), parent ∈ branches.val ∧
          Bip32.ckdPriv (Meaning.privateKey parent) item.key.path.index.val = some (Meaning.privateKey child) ∧
          Secp256k1.publicKey (number child.secret) = some (Meaning.bytes item.key.public_key.val) ∧
          Secp256k1.Signed (Meaning.bytes item.key.public_key.val) (Meaning.bytes item.digest.val)
            (Meaning.bytes raw.val) ∧ Meaning.signature signature = der (Meaning.bytes raw.val) ∧
          8 ≤ signature.length.val ∧ signature.length.val ≤ 72
      | Err _ => True ⦄ := by
  unfold shared_review.sign_one
  simp only [lift, Std.bind_ok]
  have small := UScalar.cast_fromBool_bound_eq .Usize item.key.path.change
  step as ⟨ parent, hp ⟩
  have mem : parent ∈ branches.val := by rw [hp]; exact List.getElem_mem ..
  step with Derive.child_spec laws parent (valid _ mem) item.key.path.index as ⟨ r, derived ⟩
  rcases r with child | e
  swap
  · question_mark
  question_mark
  simp only [derive.PrivateKey.public_key]
  step with Derive.public_key_spec laws child.secret as ⟨ r, point ⟩
  rcases r with pointBytes | e
  swap
  · question_mark
  question_mark
  step as ⟨ different, compared ⟩
  split
  · simp
  rename_i same
  have eq : Meaning.bytes pointBytes.val = Meaning.bytes item.key.public_key.val := by
    by_contra ne
    exact same (compared.mpr ne)
  change Secp256k1.publicKey (number child.secret) = some (Meaning.bytes pointBytes.val) at point
  rw [eq] at point
  obtain ⟨ candidate, made, - ⟩ := comes_back (laws.sign child.secret item.digest)
  simp only [derive.PrivateKey.sign, made, Std.bind_ok]
  rcases candidate with - | raw
  · question_mark
  question_mark
  step with laws.verify item.key.public_key item.digest raw as ⟨ verified, sound ⟩
  split
  · rename_i accepted
    step with Der.encode_spec raw as ⟨ signature, hd, lo, hi ⟩
    exact ⟨parent, child, raw, mem, derived.2, point, sound accepted, hd, lo, hi⟩
  · simp

end Proofs.Shared
