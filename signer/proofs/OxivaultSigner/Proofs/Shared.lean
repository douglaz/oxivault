import OxivaultSigner.Generated.SharedReview
import OxivaultSigner.Proofs.Der
import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Proofs.Equal
import OxivaultSigner.Proofs.Digest
import OxivaultSigner.Proofs.Signed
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


private def MatchesBefore (keys : List descriptor.DescriptorSigner)
    (fingerprint : Array U8 4#usize) (upto : Nat) (found : Option Usize) : Prop :=
  (∀ i signer, i < upto → keys[i]? = some signer →
    (Meaning.bytes signer.fingerprint.val = Meaning.bytes fingerprint.val ↔
      found.map UScalar.val = some i)) ∧
  ∀ j, found = some j → j.val < upto

def UniqueFingerprint (keys : List descriptor.DescriptorSigner) (fp : Array U8 4#usize)
    (own : Nat) : Prop :=
  (∃ k, keys[own]? = some k ∧ Meaning.bytes k.fingerprint.val = Meaning.bytes fp.val) ∧
  ∀ i k, keys[i]? = some k → Meaning.bytes k.fingerprint.val = Meaning.bytes fp.val → i = own

private theorem fingerprint_loop_spec
    (keys : Slice descriptor.DescriptorSigner) (fingerprint : Array U8 4#usize)
    (iter : core.ops.range.Range Usize) (found : Option Usize) (last : iter.end.val = keys.val.length)
    (bounded : iter.start.val ≤ iter.end.val)
    (prefixOk : MatchesBefore keys.val fingerprint iter.start.val found) :
    descriptor.find_fingerprint_loop iter keys fingerprint found ⦃ answer =>
      match answer with
      | Ok i => MatchesBefore keys.val fingerprint keys.val.length (some i)
      | Err _ => ∀ i, ¬ UniqueFingerprint keys.val fingerprint i ⦄ := by
  unfold descriptor.find_fingerprint_loop
  step as ⟨ o, next, r ⟩
  rcases r with ⟨ more, rfl, nextStart, nextEnd ⟩ | ⟨ done, rfl ⟩
  · have inside : iter.start.val < keys.val.length := by omega
    step as ⟨ signer, atIndex ⟩
    have atIndex : keys.val[iter.start.val]? = some signer := by
      simp [List.getElem?_eq_getElem inside, atIndex]
    step as ⟨ b, equal ⟩
    have invariant {saved : Option Usize}
        (earlier : ∀ j, j < iter.start.val → (saved.map UScalar.val = some j ↔ found.map UScalar.val = some j))
        (selected : Meaning.bytes signer.fingerprint.val = Meaning.bytes fingerprint.val ↔
          saved.map UScalar.val = some iter.start.val)
        (before : ∀ j, saved = some j → j.val < iter.start.val + 1) :
        MatchesBefore keys.val fingerprint next.start.val saved := by
      rw [nextStart]
      refine ⟨?_, before⟩
      intro j named lt lookup
      by_cases earlierIdx : j < iter.start.val
      · exact (prefixOk.1 j named earlierIdx lookup).trans (earlier j earlierIdx).symm
      · have same : j = iter.start.val := by omega
        subst j
        rw [lookup] at atIndex
        cases atIndex
        exact selected
    split
    · rename_i yes
      cases found with
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, if_false]
        apply fingerprint_loop_spec keys fingerprint next (some iter.start) (by rw [nextEnd, last]) (by rw [nextEnd, nextStart]; omega)
        apply invariant
        · intro j past
          simp only [Option.map_some, Option.some.injEq, Option.map_none, reduceCtorEq, iff_false]
          omega
        · simp [equal.mp yes]
        · intro j same
          cases same
          omega
      | some earlier =>
        simp only [core.option.Option.is_some, Option.isSome_some, ite_true, WP.spec_ok]
        intro i unique
        have old := prefixOk.2 earlier rfl
        have lookup := List.getElem?_eq_getElem (l := keys.val) (i := earlier.val) (by omega)
        have prev := unique.2 _ _ lookup ((prefixOk.1 _ _ old lookup).mpr rfl)
        have now := unique.2 _ _ atIndex (equal.mp yes)
        omega
    · rename_i no
      apply fingerprint_loop_spec keys fingerprint next found (by rw [nextEnd, last]) (by rw [nextEnd, nextStart]; omega)
      apply invariant (fun _ _ => Iff.rfl)
      · simp only [iff_false_intro (fun same => no (equal.mpr same)), false_iff]
        cases found with
        | none => simp
        | some earlier =>
          have was := prefixOk.2 earlier rfl
          simp only [Option.map_some, Option.some.injEq]
          omega
      · intro j saved
        have was := prefixOk.2 j saved
        omega
  · cases found with
    | none =>
      simp only [WP.spec_ok]
      rintro i ⟨⟨k, h, eq⟩, _⟩
      have lt := (List.getElem?_eq_some_iff.mp h).choose
      exact nomatch (prefixOk.1 i k (by omega) h).mp eq
    | some i =>
      simp only [WP.spec_ok]
      refine ⟨?_, ?_⟩
      · intro j signer lt named
        exact prefixOk.1 j signer (by omega) named
      · intro j isFound
        cases isFound
        have old := prefixOk.2 i rfl
        omega
termination_by iter.end.val - iter.start.val
decreasing_by all_goals simp_all; omega

/-- A successful search identifies the unique signer with the given fingerprint. -/
theorem find_fingerprint_spec (keys : Slice descriptor.DescriptorSigner)
    (fingerprint : Array U8 4#usize) :
    descriptor.find_fingerprint keys fingerprint ⦃ answer =>
      match answer with
      | Ok own => UniqueFingerprint keys.val fingerprint own.val
      | Err _ => ∀ i, ¬ UniqueFingerprint keys.val fingerprint i ⦄ := by
  unfold descriptor.find_fingerprint
  have size : (Slice.len keys).val = keys.val.length := rfl
  have first : MatchesBefore keys.val fingerprint (0#usize).val none := by
    constructor <;> simp
  apply WP.spec_mono (fingerprint_loop_spec keys fingerprint
    ⟨0#usize, Slice.len keys⟩ none size (by simp) first)
  rintro (own | e) h
  · have hi := h.2 own rfl
    constructor
    · refine ⟨keys.val[own.val], List.getElem?_eq_getElem hi, ?_⟩
      exact (h.1 _ _ hi (List.getElem?_eq_getElem hi)).mpr rfl
    · intro i signer lookup same
      have lt : i < keys.val.length := List.getElem?_eq_some_iff.mp lookup |>.choose
      exact (Option.some.inj ((h.1 i signer lt lookup).mp same)).symm
  · exact h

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

abbrev PrivateBranch := core.result.Result derive.PrivateKey refusal.Refusal

/-- The ECDSA signature is checked against the public child from the reviewed script, and the
private child used for signing had to serialize to that same public key. -/
theorem checked_shared_signature {C : Type} {inst : curve.Curve C} {c : C}
    (laws : CurveLaws inst c) (branches : Array PrivateBranch 2#usize) (item : review.ToSign)
    (valid : ∀ key, Ok key ∈ branches.val → Derive.Valid key) :
    shared_review.sign_one inst c branches item ⦃ answer =>
      match answer with
      | Ok signature => ∃ (parent child : derive.PrivateKey) (raw : Array U8 64#usize), Ok parent ∈ branches.val ∧
          branches.val[if item.key.path.change then 1 else 0]? = some (Ok parent) ∧
          inst.sign c child.secret item.digest = ok (some raw) ∧
          inst.verify c item.key.public_key item.digest raw = ok true ∧
          Bip32.ckdPriv (Meaning.privateKey parent) item.key.path.index.val = some (Meaning.privateKey child) ∧
          Secp256k1.publicKey (number child.secret) = some (Meaning.bytes item.key.public_key.val) ∧
          Secp256k1.Signed (Meaning.bytes item.key.public_key.val) (Meaning.bytes item.digest.val)
            (Meaning.bytes raw.val) ∧ Meaning.signature signature = der (Meaning.bytes raw.val) ∧
          8 ≤ signature.length.val ∧ signature.length.val ≤ 72
      | Err _ => True ⦄ := by
  unfold shared_review.sign_one
  simp only [lift, Std.bind_ok]
  have small := UScalar.cast_fromBool_bound_eq .Usize item.key.path.change
  step as ⟨ branch, hp ⟩
  rcases branch with parent | e
  swap
  · question_mark
  question_mark
  have mem : Ok parent ∈ branches.val := by rw [hp]; exact List.getElem_mem ..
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
  obtain ⟨verified, checked, sound⟩ := comes_back (laws.verify item.key.public_key item.digest raw)
  rw [checked, Std.bind_ok]
  split
  · rename_i accepted
    step with Der.encode_spec raw as ⟨ signature, hd, lo, hi ⟩
    refine ⟨parent, child, raw, mem, ?_, made, by rw [checked, accepted],
      derived.2, point, sound accepted, hd, lo, hi⟩
    rw [hp, List.getElem?_eq_getElem (by split <;> simp)]
    have branch : (UScalar.cast_fromBool .Usize item.key.path.change).val =
        if item.key.path.change then 1 else 0 := by cases item.key.path.change <;> simp [UScalar.cast_fromBool_val_eq]
    simp [branch]
  · simp

/-- Shared inputs may use the usual funding rules only when they carry the previous transaction. -/
theorem shared_funding_spec (file : psbt.Psbt) (i : Usize) (p : Psbt) (t : Spec.Transaction)
    (h : IsFile file p t) (m : Map) (input : Spec.Input)
    (atMap : p.inputs[i.val]? = some m) (atInput : t.inputs[i.val]? = some input) :
    shared_review.shared_funding file i ⦃ answer =>
      match answer with
      | Ok spent => (∃ bytes, m.Has inNonWitnessUtxo (some bytes)) ∧
          Funding m input (Meaning.output spent)
      | Err _ => ∀ spent, (∃ bytes, m.Has inNonWitnessUtxo (some bytes)) → ¬ Funding m input spent ⦄ := by
  unfold shared_review.shared_funding
  step with input_map_spec file i p t h as ⟨ r, contents ⟩
  rcases r with map | e
  swap
  · simp [List.getElem?_eq_none contents] at atMap
  question_mark
  obtain ⟨ actual, tail, named, fits, encoding ⟩ := contents
  obtain rfl := Option.some.inj (atMap.symm.trans named)
  step with find_spec map 0#u64 _ tail fits encoding as ⟨ r, found ⟩
  rcases r with (_ | previous) | e
  · question_mark
    simp only [Option.isNone_none, ite_true, WP.spec_ok]
    intro candidate bytes present _
    have impossible : (none : Option (List UInt8)) = some bytes := has_unique found present
    cases impossible
  swap
  · question_mark
    intro candidate bytes present _
    exact found _ present
  question_mark
  simp only [Option.isNone_some, Bool.false_eq_true, ite_false,
    psbt.Psbt.impl.transaction, bind_ok]
  step with Proofs.input_spec file.transaction i t h.transaction as ⟨ r, named ⟩
  rcases r with spentInput | e
  swap
  · simp [List.getElem?_eq_none named] at atInput
  question_mark
  obtain rfl := Option.some.inj (atInput.symm.trans named)
  apply WP.spec_mono (funding_spec map spentInput m tail fits encoding)
  rintro (spent | e) proof
  · exact ⟨⟨_, found⟩, proof⟩
  · exact fun spent _ _ => proof spent

theorem shared_to_sign_spec (file : psbt.Psbt) (reviewed : Slice keys.WalletKey) (i : Usize)
    (p : Psbt) (t : Spec.Transaction) (h : IsFile file p t) (m : Map) (input : Spec.Input)
    (atMap : p.inputs[i.val]? = some m) (atInput : t.inputs[i.val]? = some input)
    (script : List UInt8) (witness : m.Has 5 (some script)) (short : script.length ≤ 252)
    (stored : keys.WalletKey) (atKey : reviewed.val[i.val]? = some stored) :
    shared_review.shared_to_sign file reviewed i ⦃ answer =>
      match answer with
      | Ok item => item.key = stored ∧ ∃ spent, Funding m input spent ∧
          Meaning.bytes item.digest.val = t.witnessDigest input script spent.amount
      | Err _ => True ⦄ := by
  unfold shared_review.shared_to_sign
  step with shared_funding_spec file i p t h m input atMap atInput as ⟨ r, funded ⟩
  rcases r with spent | e
  swap
  · question_mark
  question_mark
  step with input_map_spec file i p t h as ⟨ r, contents ⟩
  rcases r with map | e
  swap
  · question_mark
  question_mark
  obtain ⟨ actual, tail, named, fits, encoding ⟩ := contents
  obtain rfl := Option.some.inj (atMap.symm.trans named)
  step with find_spec map _ _ tail fits encoding as ⟨ r, found ⟩
  rcases r with (_ | raw) | e
  · question_mark
  swap
  · question_mark
  question_mark
  simp only [shared_review.IN_WITNESS_SCRIPT, Option.map_some] at found
  have bytes : Meaning.bytes raw.val = script := Option.some.inj (has_unique found witness)
  have bound : raw.val.length ≤ 252 := by rw [← bytes_length, bytes]; exact short
  have ⟨lt, get⟩ := List.getElem?_eq_some_iff.mp atKey
  step as ⟨ key, equals ⟩
  have same : key = stored := equals.trans get
  simp only [psbt.Psbt.impl.transaction, bind_ok]
  step with witness_digest_spec file.transaction i raw spent.amount t h.transaction bound as ⟨ r, hashed ⟩
  rcases r with digest | e
  swap
  · question_mark
  question_mark
  obtain ⟨ candidate, indexed, hash ⟩ := hashed
  have sameInput := Option.some.inj (indexed.symm.trans atInput)
  rw [bytes, sameInput] at hash
  exact ⟨same, Meaning.output spent, funded.2, hash⟩

/-- The writer copies the original fields and appends exactly one ECDSA partial-signature field. -/
theorem write_shared_input_spec (map out : Slice U8) (key : keys.WalletKey)
    (signature : signed.Signature) (start : Usize) (m : Map) (tail : List UInt8)
    (encoding : Meaning.bytes map.val = m.bytes ++ tail) (fits : m.Fits)
    (room : m.length ≤ maxFields) (legacy : key.path.taproot = false)
    (der : FitsBuffer signature) (copied : List UInt8) (written : Written out start copied) :
    shared_review.write_shared_input map key signature out start ⦃ answer out' =>
      out'.val.length = out.val.length ∧
      match answer with
      | .Ok next => NoneYet m (Meaning.key key) ∧ Written out' next (copied ++
          Map.bytes (m ++ [signatureField (Meaning.key key) (Meaning.signature signature)]))
      | .Err _ => NoneYet m (Meaning.key key) → out.val.length <
          (copied ++ Map.bytes (m ++ [signatureField (Meaning.key key) (Meaning.signature signature)])).length ⦄ := by
  unfold shared_review.write_shared_input
  simp only [lift, Std.bind_ok]
  step with signature_key_spec key.public_key.to_slice (by simp [Array.val_to_slice]) as ⟨ field, hf ⟩
  have enough := der.2
  step as ⟨ value, hpart ⟩
  have part : Meaning.bytes value.val = Meaning.signature signature := by
    rw [Meaning.signature]
    simp_all [List.slice]
  have len : value.val.length ≤ 72 := by
    rw [← bytes_length, part]
    simp only [Meaning.signature, bytes_length, List.length_take]
    omega
  refine write_field_spec _ _ _ _ _ _ m tail fits room encoding (Meaning.key key)
    (Meaning.signature signature) ?_ ?_ ?_ ?_ copied written
  · simp [signatureField, Meaning.key, Meaning.path, Spec.originKey, legacy, partialSig_key, Array.val_to_slice, hf]
  · rw [part]
    simp only [signatureField, Meaning.key, Meaning.path, legacy, Bool.false_eq_true, ite_false, partialSig]
    simp [Array.val_to_slice, Array.make, Meaning.bytes, Meaning.byte, core_rs.digest.SIGHASH_ALL, sighashAll]
  · simp
  · simp; omega

end Proofs.Shared
