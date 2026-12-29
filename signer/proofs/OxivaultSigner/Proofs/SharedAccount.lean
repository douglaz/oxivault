import OxivaultSigner.Proofs.Shared
import OxivaultSigner.Meaning.Shared

/-! # Binding the descriptor to the seed -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs shared_wallet
open Spec.Shared Meaning.Shared

namespace Proofs.Shared

private def Selected (w : Wallet) (fp : List UInt8) (own : Nat) : Prop :=
  (∃ s, w.signers[own]? = some s ∧ s.fingerprint = fp) ∧
    ∀ j s, w.signers[j]? = some s → s.fingerprint = fp → j = own

private theorem lookup (d : descriptor.Descriptor) (w : Wallet) (h : Represents d w)
    (i : Nat) (s : Signer) (atIndex : w.signers[i]? = some s) :
    ∃ k, (d.signers.val.take d.count.val)[i]? = some k ∧
      Meaning.bytes k.fingerprint.val = s.fingerprint := by
  have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
  have small := h.valid.2.2.1
  let j : Usize := UScalar.ofNatCore i (by scalar_tac)
  have e : j.val = i := by simp [j]
  obtain ⟨k, _, _, named, fp, _⟩ := h.entry j s (by rw [e]; exact atIndex)
  rw [e] at named
  exact ⟨k, by simp [List.getElem?_take, h.count, lt, named], fp⟩

private theorem selected_iff (d : descriptor.Descriptor) (w : Wallet) (h : Represents d w)
    (fp : Array U8 4#usize) (i : Nat) :
    UniqueFingerprint (d.signers.val.take d.count.val) fp i ↔ Selected w (Meaning.bytes fp.val) i := by
  have back (j : Nat) (k : descriptor.DescriptorSigner)
      (atIndex : (d.signers.val.take d.count.val)[j]? = some k) :
      ∃ s, w.signers[j]? = some s ∧ Meaning.bytes k.fingerprint.val = s.fingerprint := by
    have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
    rw [List.length_take, h.count] at lt
    have named := List.getElem?_eq_getElem (l := w.signers) (i := j) (by omega)
    obtain ⟨k', eq, bytes⟩ := lookup d w h _ _ named
    obtain rfl := Option.some.inj (eq.symm.trans atIndex)
    exact ⟨_, named, bytes⟩
  constructor
  · rintro ⟨⟨k, atKey, eq⟩, unique⟩
    obtain ⟨s, atSigner, hf⟩ := back _ _ atKey
    refine ⟨⟨s, atSigner, hf.symm.trans eq⟩, ?_⟩
    intro j other named same
    obtain ⟨k', atOther, hf'⟩ := lookup d w h _ _ named
    exact unique _ _ atOther (hf'.trans same)
  · rintro ⟨⟨s, atSigner, eq⟩, unique⟩
    obtain ⟨k, atKey, hf⟩ := lookup d w h _ _ atSigner
    refine ⟨⟨k, atKey, hf.trans eq⟩, ?_⟩
    intro j other named same
    obtain ⟨s', atOther, hf'⟩ := back _ _ named
    exact unique _ _ atOther (hf'.symm.trans same)

private theorem own_spec (d : descriptor.Descriptor) (w : Wallet) (h : Represents d w)
    (fp : Array U8 4#usize) :
    descriptor.Descriptor.own_signer d fp ⦃ r => match r with
      | Ok i => Selected w (Meaning.bytes fp.val) i.val
      | Err _ => ∀ i, ¬ Selected w (Meaning.bytes fp.val) i ⦄ := by
  unfold descriptor.Descriptor.own_signer
  have bound : d.count.val ≤ 5 := h.count ▸ h.valid.2.2.1
  step as ⟨ signers, hs ⟩
  have e : signers.val = d.signers.val.take d.count.val := by
    simp [hs, Array.val_to_slice, List.slice]
  apply WP.spec_mono (find_fingerprint_spec signers fp)
  rintro (own | refusal) result
  · rw [e] at result
    exact (selected_iff d w h fp _).mp result
  · rw [e] at result
    exact fun i selected => result i ((selected_iff d w h fp i).mpr selected)

variable {C : Type} {inst : curve.Curve C} {c : C}

/-- In a represented descriptor, the search and all private-key checks accept exactly
the account in OwnSigner. This is the part of S2 following Descriptor.read. -/
theorem session_of_descriptor (laws : Meaning.CurveLaws inst c)
    (master : derive.Master) (m : Spec.Bip32.PrivateKey) (valid : Derive.IsMaster master m)
    (text : Slice U8) (d : descriptor.Descriptor) (w : Wallet)
    (parsed : descriptor.Descriptor.read inst c text = ok (Ok d)) (stands : Represents d w) :
    WalletSession.new inst c master text ⦃ r => match r with
      | Ok s => s.position.val = 0 ∧ s.wallet.master = master ∧ Bound s.wallet m w
      | Err _ => ¬ ∃ i a, OwnSigner m w i a ⦄ := by
  obtain ⟨root, pk, fp⟩ := valid.fingerprint
  have selects (i a : Nat) (h : OwnSigner m w i a) :
      Selected w (Meaning.bytes master.fingerprint.val) i := by
    obtain ⟨_, s, root', _, named, _, pk', same, unique, _⟩ := h
    obtain rfl := Option.some.inj (pk'.symm.trans pk)
    rw [fp, ← same]
    exact ⟨⟨s, named, rfl⟩, unique⟩
  unfold WalletSession.new
  rw [parsed]
  question_mark
  simp only [derive.Master.impl.fingerprint, Std.bind_ok]
  step with own_spec d w stands master.fingerprint as ⟨ r, found ⟩
  rcases r with i | e
  swap
  · question_mark
    rintro ⟨i, a, h⟩
    exact found i (selects i a h)
  question_mark
  obtain ⟨⟨s, named, same⟩, unique⟩ := found
  obtain ⟨k, origin, pub, get, _, point, chain, entry, _, _, _, _, account⟩ :=
    stands.entry i s named
  have identifies {j a : Nat} (own : OwnSigner m w j a) :
      s.path = accountPath a ∧ ∃ derived, Spec.Bip32.derive m s.path = some derived ∧
        Spec.Secp256k1.publicKey derived.k = some s.key.point ∧ derived.c = s.key.chain := by
    obtain rfl := (selects j a own).2 _ _ named same
    obtain ⟨_, other, _, derived, named', path, _, _, _, rest⟩ := own
    obtain rfl := Option.some.inj (named'.symm.trans named)
    exact ⟨path, derived, rest⟩
  rw [entry]
  simp only [Std.bind_ok]
  step with account as ⟨ r, path ⟩
  rcases r with a | e
  swap
  · question_mark
    rintro ⟨j, a, own⟩
    exact path a own.1 (identifies own).1
  question_mark
  obtain ⟨small, path⟩ := path
  step with shared_account_spec laws master a valid.valid as ⟨ r, result ⟩
  have possible {j n : Nat} (own : OwnSigner m w j n) :
      ∃ derived, Spec.Bip32.derive (Meaning.privateKey master.key) (accountPath a.val) =
        some derived ∧ Spec.Secp256k1.publicKey derived.k = some (Meaning.bytes k.key.point.val) ∧
        derived.c = Meaning.bytes k.key.chain.val := by
    rw [valid.key, ← path, point, chain]
    exact (identifies own).2
  rcases r with child | e
  swap
  · question_mark
    rintro ⟨j, n, own⟩
    obtain ⟨_, derived, _⟩ := possible own
    rw [result.resolve_left (Nat.not_le_of_lt small)] at derived
    contradiction
  question_mark
  obtain ⟨_, _, derived⟩ := result
  have necessary {j n : Nat} (own : OwnSigner m w j n) :
      Spec.Secp256k1.publicKey (Meaning.number child.secret) =
        some (Meaning.bytes k.key.point.val) ∧
      Meaning.bytes child.chain_code.val = Meaning.bytes k.key.chain.val := by
    obtain ⟨_, eq, checks⟩ := possible own
    obtain rfl := Option.some.inj (eq.symm.trans derived)
    exact checks
  have ⟨inside, atKey⟩ := List.getElem?_eq_some_iff.mp get
  step as ⟨ stored, hs ⟩
  obtain rfl : stored = k := hs.trans atKey
  simp only [derive.PrivateKey.public_key]
  step with Derive.public_key_spec laws child.secret as ⟨ r, publicEq ⟩
  rcases r with pkBytes | e
  swap
  · question_mark
    rintro ⟨j, n, own⟩
    rw [(necessary own).1] at publicEq
    contradiction
  question_mark
  step as ⟨ b, hb ⟩
  split
  · rename_i bad
    simp only [WP.spec_ok]
    rintro ⟨j, n, own⟩
    exact hb.mp bad (Option.some.inj (publicEq.symm.trans (necessary own).1))
  rename_i good
  simp only [derive.PrivateKey.impl.chain_code, Std.bind_ok]
  step as ⟨ b', hb' ⟩
  split
  · rename_i bad
    simp only [WP.spec_ok]
    rintro ⟨j, n, own⟩
    exact hb'.mp bad (necessary own).2
  rename_i good'
  simp only [WP.spec_ok]
  refine ⟨rfl, trivial, stands, valid.key, small, s, root, Meaning.privateKey child, named,
    path, pk, same.trans fp, ?_, ?_, ?_, ?_⟩
  · rw [same]; exact unique
  · rw [path, ← valid.key]; exact derived
  · rw [← point, ← not_ne_iff.mp (mt hb.mpr good)]; exact publicEq
  · rw [← chain]; exact not_ne_iff.mp (mt hb'.mpr good')

end Proofs.Shared
