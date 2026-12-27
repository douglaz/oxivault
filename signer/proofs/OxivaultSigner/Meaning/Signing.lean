import OxivaultSigner.Meaning.Curve
import OxivaultSigner.Spec.Signed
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

/-- The ECDSA verifier was asked about these exact bytes. -/
structure EcdsaChecked (t : Spec.Transaction) (input : Spec.Input) (spent : Spec.Output × Spec.Key)
    (signature : List UInt8) : Prop where
  accepted : ∃ key digest s, inst.verify curve key digest s = ok true ∧
    bytes key.val = spent.2.publicKey ∧ bytes digest.val = digestFor t input spent ∧
    bytes s.val = signature
  signed : Signed spent.2.publicKey (digestFor t input spent) signature

/-- Check the algorithm, public key and message for this particular input. -/
def Checked (t : Spec.Transaction) (coins : List Spec.Output) (i : Nat) (input : Spec.Input)
    (row : Spec.Output × Spec.Key) : Spec.Raw → Prop
  | .ecdsa raw => row.2.path.taproot = false ∧ EcdsaChecked inst curve t input row raw
  | .schnorr raw => row.2.path.taproot = true ∧
      TapChecked inst curve (row.1.script.drop 2) (t.tapDigest coins i) raw

/-- One checked signature at each input position, with the same list of spent outputs. -/
def AllChecked (t : Spec.Transaction) (spent : List (Spec.Output × Spec.Key)) :
    List Spec.Raw → Prop :=
  List.Forall₂ (fun ((input, i), row) raw =>
    Checked inst curve t (spent.map (·.1)) i input row raw) (t.inputs.zipIdx.zip spent)

/-- The library has not done its work: it gave no signature for a valid private key, or one that its
own verifier refuses for the public key of that private key. -/
def LibraryFails : Prop :=
  SchnorrFails inst curve ∨
  ∃ secret digest key, publicKey (number secret) = some (bytes key.val) ∧
    (inst.sign curve secret digest = ok none ∨
      ∃ s, inst.sign curve secret digest = ok (some s) ∧ inst.verify curve key digest s = ok false)

end Meaning
