
import OxivaultSigner.Proofs.Shared
import OxivaultSigner.Proofs.Laws
import OxivaultSigner.Meaning.Shared

/-! # From a checked shared input to a signature over the witness script -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs
open Spec Spec.Shared Meaning.Shared

namespace Proofs.Shared

private theorem push_offset (keys : List (List UInt8)) (key : List UInt8) (mem : key ∈ keys)
    (size : ∀ k ∈ keys, k.length = 33) (tail : List UInt8) :
    let script := keys.flatMap (fun k => 33 :: k) ++ tail
    ∃ j, (script.drop (1 + 34*j)).take 33 = key ∧ script[34*j]? = some 33 := by
  induction keys with
  | nil => contradiction
  | cons k ks ih =>
    have len := size k (by simp)
    rcases List.mem_cons.mp mem with rfl | rest
    · refine ⟨0, ?_, ?_⟩
      · simp [List.append_assoc]; exact List.take_left' len
      · simp
    obtain ⟨j, data, tag⟩ := ih rest (fun x h => size x (by simp [h]))
    refine ⟨j+1, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.append_assoc]
      rw [show 1 + 34*(j+1) = (33::k).length + (1+34*j) by simp [len]; omega,
        ← List.drop_drop, List.drop_left]
      exact data
    · simp only [List.flatMap_cons, List.append_assoc]
      rw [List.getElem?_append_right (by simp [len])]
      convert tag using 2
      simp [len]; omega

private theorem child_size (s : Signer) (change : Bool) (i : Nat) (child : PublicChild)
    (h : childAt s.key change i = some child) : child.point.length = 33 := by
  unfold childAt at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨parent, _, h⟩ := h
  unfold ckdPub at h
  split at h
  · contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨point, tweak, eq⟩ := h
  obtain rfl := Option.some.inj eq
  exact Laws.tweakPublic_length _ _ _ tweak

private theorem derived_points {signers : List Signer} {children : List PublicChild}
    {change : Bool} {i : Nat} {key : List UInt8}
    (h : (signers.mapM fun s => childAt s.key change i) = some children) :
    (∀ key ∈ children.map (·.point), key.length = 33) ∧
    ∀ s ∈ signers, (childAt s.key change i).map (·.point) = some key →
      key ∈ children.map (·.point) := by
  induction signers generalizing children with
  | nil => simp_all
  | cons s ss ih =>
    rw [List.mapM_cons] at h
    cases hd : childAt s.key change i <;>
      cases ht : ss.mapM (fun s => childAt s.key change i) <;> simp [hd, ht] at h
    subst children
    obtain ⟨size, mem⟩ := ih ht
    constructor
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | later
      · exact child_size _ _ _ _ hd
      · exact size k later
    · intro a ha eq
      rcases List.mem_cons.mp ha with rfl | later
      · rw [hd, Option.map_some] at eq
        exact List.mem_cons.mpr (Or.inl (Option.some.inj eq).symm)
      · exact List.mem_cons.mpr (Or.inr (mem a later eq))

theorem point_in_script {w : Spec.Shared.Wallet} {own account kind : Nat} {s : Signer}
    {m : Spec.Map} {script : List UInt8} {wit : Spec.Shared.Witness}
    (h : Spec.Shared.Matches w own account s m kind script wit) :
    ∃ j, (wit.script.drop (2 + 34*j)).take 33 = wit.point ∧ wit.script[1+34*j]? = some 33 := by
  obtain ⟨_, _, named, point, made, _⟩ := h
  unfold Spec.Shared.witnessScript at made
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at made
  obtain ⟨cs, all, made⟩ := made
  split at made
  swap
  · contradiction
  rw [← Option.some.inj made]
  obtain ⟨size, mem⟩ := derived_points (key := wit.point) all
  have present := mem s (List.mem_of_getElem? named) point
  let cmp := fun a b => decide (ofBigEndian a ≤ ofBigEndian b)
  have perm := List.mergeSort_perm (cs.map (·.point)) cmp
  obtain ⟨j, bytes, tag⟩ := push_offset _ _ (perm.mem_iff.mpr present)
    (fun k hk => size k (perm.mem_iff.mp hk)) [UInt8.ofNat (80 + cs.length), 174]
  refine ⟨j, ?_, ?_⟩
  · rw [show 2 + 34*j = 1 + 34*j + 1 by omega]
    simpa [sortedScript, cmp] using bytes
  · rw [show 1 + 34*j = 34*j + 1 by omega]
    simpa [sortedScript, cmp] using tag



/-- Both cached private keys were derived from this master, at the approved account. -/
structure PrivateBranches (master : Bip32.PrivateKey) (account : Nat)
    (branches : Array PrivateBranch 2#usize) : Prop where
  valid : ∀ key, Ok key ∈ branches.val → Derive.Valid key
  derived : ∀ i parent, branches.val[i]? = some (Ok parent) →
    Bip32.derive master (accountPath account ++ [i]) = some (Meaning.privateKey parent)

/-- A successful signature for a reviewed slot was created by the indicated child and
verified against a compressed point actually pushed into the signed witness script. -/
theorem signed_input {C : Type} {inst : curve.Curve C} {c : C} (laws : Meaning.CurveLaws inst c)
    (file : psbt.Psbt) (reviewed : Slice keys.WalletKey) (i : Usize)
    (p : Psbt) (t : Spec.Transaction) (h : IsFile file p t) (m : Map) (input : Spec.Input)
    (atMap : p.inputs[i.val]? = some m) (atInput : t.inputs[i.val]? = some input)
    (stored : keys.WalletKey) (atKey : reviewed.val[i.val]? = some stored)
    (w : Spec.Shared.Wallet) (own account : Nat) (s : Signer) (spent : Spec.Output)
    (script : List UInt8) (short : script.length ≤ 173)
    (reviewedInput : SpendsShared w own account s m input spent
      ⟨Meaning.path stored.path, Meaning.bytes stored.public_key.val, script⟩)
    (master : Bip32.PrivateKey) (branches : Array PrivateBranch 2#usize)
    (cache : PrivateBranches master account branches)
    (item : review.ToSign) (digest : shared_review.shared_to_sign file reviewed i = ok (Ok item))
    (signature : signed.Signature) (signed : shared_review.sign_one inst c branches item = ok (Ok signature)) :
    ∃ raw, Meaning.signature signature = der raw ∧
      8 ≤ signature.length.val ∧ signature.length.val ≤ 72 ∧
      Checked inst c master t input
        (spent, ⟨Meaning.path stored.path, Meaning.bytes stored.public_key.val, script⟩) raw := by
  obtain ⟨funding, _, _, witness, matchesKey⟩ := reviewedInput
  obtain ⟨r, made, spec⟩ := comes_back (shared_to_sign_spec file reviewed i p t h m input
    atMap atInput script witness (by omega) stored atKey)
  obtain rfl := Result.ok_injective (made.symm.trans digest)
  obtain ⟨same, output, funded, hashed⟩ := spec
  obtain rfl := funding_unique funded funding
  subst stored
  obtain ⟨r, made, spec⟩ := comes_back (checked_shared_signature laws branches item cache.valid)
  obtain rfl := Result.ok_injective (made.symm.trans signed)
  obtain ⟨parent, child, raw, _, atParent, sign, verify, derived, point, valid, encoded, lo, hi⟩ := spec
  refine ⟨_, encoded, lo, hi, point_in_script matchesKey, ?_, Meaning.privateKey child,
    child.secret, item.key.public_key, item.digest, raw, ?_, point, rfl, rfl, hashed, rfl, sign, verify⟩
  · rw [hashed] at valid
    exact valid
  · have branch := cache.derived _ _ atParent
    have acc : item.key.path.account.val = account := matchesKey.1
    simp only [Meaning.path, acc, Bip32.derive, List.foldlM_append, List.foldlM_cons,
      List.foldlM_nil] at branch ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at branch
    obtain ⟨root, hr, key, hk, eq⟩ := branch
    subst key
    simp [hr, hk, derived]

end Proofs.Shared
