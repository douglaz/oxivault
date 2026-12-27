import OxivaultSigner.Meaning.Curve
import OxivaultSigner.Spec.Digest
import OxivaultSigner.Spec.Wallet

/-!
# A signature that has been checked
-/

open Aeneas Aeneas.Std Result
open Spec.Secp256k1 (publicKey Signed)

namespace Meaning

variable {C : Type} (inst : core_rs.curve.Curve C) (curve : C)

/-- BIP-340. The independent verifier was actually asked about these bytes. -/
structure TapChecked (key digest signature : List UInt8) : Prop where
  accepted : ∃ pk d s, inst.verify_schnorr curve pk d s = ok true ∧
    bytes pk.val = key ∧ bytes d.val = digest ∧ bytes s.val = signature
  signed : Spec.Schnorr.Signed key digest signature

/-- A signing failure or an independent rejection, with a valid signing key
and its corresponding x-only public key. -/
def SchnorrFails : Prop :=
  ∃ secret digest Q, publicKey (number secret) = some Q ∧
    (inst.sign_schnorr curve secret digest = ok none ∨
      ∃ key s, bytes key.val = Q.drop 1 ∧ inst.sign_schnorr curve secret digest = ok (some s) ∧
        inst.verify_schnorr curve key digest s = ok false)

/-- What the input at some position has to be signed with: the digest of BIP-143, for the output that
it spends and the key which owns that. -/
def digestFor (t : Spec.Transaction) (input : Spec.Input) (spent : Spec.Output × Spec.Key) :
    List UInt8 :=
  t.digest input (Spec.hash160 spent.2.publicKey) spent.1.amount

/-- A signature, r and s in 32 bytes each, for this input of the transaction `t`. The library's
verifier was asked about this very key, digest and signature, and it said yes. By the laws, the owner
of the key has then signed the digest. -/
structure Checked (t : Spec.Transaction) (input : Spec.Input) (spent : Spec.Output × Spec.Key)
    (signature : List UInt8) : Prop where
  accepted : ∃ key digest s, inst.verify curve key digest s = ok true ∧
    bytes key.val = spent.2.publicKey ∧ bytes digest.val = digestFor t input spent ∧
    bytes s.val = signature
  signed : Signed spent.2.publicKey (digestFor t input spent) signature

/-- One checked signature for each input, in their order. `spent` has the output that each input spends,
with the key that owns it. -/
def AllChecked (t : Spec.Transaction) (spent : List (Spec.Output × Spec.Key)) :
    List (List UInt8) → Prop :=
  List.Forall₂ (fun (input, row) signature => Checked inst curve t input row signature)
    (t.inputs.zip spent)

/-- The library has not done its work: it gave no signature for a valid private key, or one that its
own verifier refuses for the public key of that private key. -/
def LibraryFails : Prop :=
  ∃ secret digest key, publicKey (number secret) = some (bytes key.val) ∧
    (inst.sign curve secret digest = ok none ∨
      ∃ s, inst.sign curve secret digest = ok (some s) ∧ inst.verify curve key digest s = ok false)

end Meaning
