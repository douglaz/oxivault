import OxivaultSigner.Generated.SharedReview
import OxivaultSigner.Meaning.Review
import OxivaultSigner.Spec.Shared

/-! # Reading a shared wallet, its two displays and a signed payment -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs shared_wallet shared_review
open Spec.Shared

namespace Meaning.Shared

/-- The origin includes the fingerprint. Each slash begins another child number. -/
def PathText (text : List UInt8) (path : List Nat) : Prop :=
  text = [] ∧ path = [] ∨ text.head? = some 47 ∧
    ((text.drop 1).splitOn 47).mapM pathStep = some path

/-- Every numbered entry must agree both with its stored key and with the text returned
to the display. The account reader accepts exactly native test-network BIP-48 paths. -/
structure Represents (d : descriptor.Descriptor) (w : Wallet) : Prop where
  required : d.required.val = w.required
  count : d.count.val = w.signers.length
  valid : w.ValidList
  entry : ∀ (i : Usize) s, w.signers[i.val]? = some s →
    ∃ k origin pub, d.signers.val[i.val]? = some k ∧
      bytes k.fingerprint.val = s.fingerprint ∧ bytes k.key.point.val = s.key.point ∧
      bytes k.key.chain.val = s.key.chain ∧
      descriptor.Descriptor.signer d i = ok (some (k.fingerprint, origin, pub)) ∧
      8 ≤ origin.val.length ∧ fingerprint ((bytes origin.val).take 8) = some s.fingerprint ∧
      PathText ((bytes origin.val).drop 8) s.path ∧ tpub (bytes pub.val) = some s.key ∧
      shared_wallet.account_number origin ⦃ r => match r with
        | Ok a => a.val < 2 ^ 31 ∧ s.path = accountPath a.val
        | Err _ => ∀ a, a < 2 ^ 31 → s.path ≠ accountPath a ⦄

structure Bound (wallet : SharedWallet) (master : Spec.Bip32.PrivateKey) (w : Wallet) : Prop where
  list : Represents wallet.descriptor w
  key : privateKey wallet.master.key = master
  own : OwnSigner master w wallet.own.val wallet.account.val

/-- The result of selecting an output, plus every amount and lock in the summary. -/
structure Shows (r : SharedReview) (told : Spec.Told) : Prop where
  output : ∀ i, SharedReview.output r i ⦃ answer => match answer with
    | Ok shown => told.outputs[i.val]? = some (shown.amount.val, destination shown.destination)
    | Err _ => told.outputs.length ≤ i.val ⦄
  others : r.facts.to_others.val = told.others
  ourselves : r.facts.to_ourselves.val = told.ourselves
  fee : ∃ n, SharedReview.fee r = ok n ∧ n.val = told.fee
  height : r.facts.lock_height.val = told.lockHeight
  delay : r.facts.delay.val = told.delay

/-- History in reverse order, including the initial and final pages. -/
inductive Walk {S : Type} (next : S → session.Key → S → Prop) (first : S) :
    S → List S → Prop
  | start : Walk next first first [first]
  | press {here seen key there} : Walk next first here seen → next here key there →
      Walk next first there (there :: seen)

def listStep (s : WalletSession) (k : session.Key) (t : WalletSession) : Prop :=
  WalletSession.press s k = ok (.Reading t)

def payStep (s : SharedPaymentSession) (k : session.Key) (t : SharedPaymentSession) : Prop :=
  SharedPaymentSession.press s k = ok (.Reading t)

def ListPage (w : Wallet) (own i : Nat) : WalletPage → Prop
  | .Threshold m n => i = 0 ∧ m.val = w.required ∧ n.val = w.signers.length
  | .Signer n ours fp path pub => n.val = i ∧ i > 0 ∧ (ours ↔ i = own + 1) ∧
      ∃ s, w.signers[i-1]? = some s ∧ bytes fp.val = s.fingerprint ∧
        PathText (bytes path.val) s.path ∧ tpub (bytes pub.val) = some s.key
  | .AllSignersRequired => i = w.signers.length + 1 ∧ w.required = w.signers.length
  | .Approve => i = w.signers.length + 1 + (if w.required = w.signers.length then 1 else 0)

def ListSeen (w : Wallet) (own : Nat) (last : WalletSession) (seen : List WalletSession) : Prop :=
  last.position.val = w.signers.length + 1 + (if w.required = w.signers.length then 1 else 0) ∧
  ∀ i ≤ last.position.val, ∃ s ∈ seen, s.position.val = i ∧
    ∃ page, WalletSession.page s = ok (Ok page) ∧ ListPage w own i page

def sharedPath (p : Spec.KeyPath) : List (List UInt8) :=
  Spec.cut 20 (ascii "m/48h/1h/" ++ Spec.decimal p.account ++ ascii "h/2h/" ++
    (if p.change then ascii "1/" else ascii "0/") ++ Spec.decimal p.index)

def rows : Spec.Destination → List (List UInt8)
  | .change p => ascii "comes back to you at" :: sharedPath p
  | .own p text => Spec.addressRows text ++ sharedPath p
  | d => d.rows

noncomputable def pages (w : Wallet) (t : Spec.Told) : List Spec.Page :=
  [⟨ascii "Shared wallet", [Spec.decimal w.required ++ ascii " of " ++ Spec.decimal w.signers.length,
    ascii "This device adds", ascii "one signature.", ascii "Other signatures",
    ascii "are not checked."]⟩] ++
  (t.outputs.zipIdx.flatMap fun ((amount, d), i) =>
    Spec.pagesOf (Spec.outputTitle (i+1) t.outputs.length d) (Spec.amountText amount :: rows d)) ++
  t.sums ++ t.warnings ++ Spec.heightPages t.lockHeight ++ Spec.delayPages t.delay ++ Spec.question

def PaymentSeen (w : Wallet) (t : Spec.Told) (last : SharedPaymentSession)
    (seen : List SharedPaymentSession) : Prop :=
  last.position.val + 1 = (pages w t).length ∧
  ∀ i page, (pages w t)[i]? = some page → ∃ s ∈ seen, s.position.val = i ∧
    ∃ shown, SharedPaymentSession.page s = ok (Ok shown) ∧ Says shown page

/-- The device signed with the private child and verified against the very point pushed
in this input's witness script. -/
def Checked {C : Type} (inst : curve.Curve C) (c : C) (master : Spec.Bip32.PrivateKey)
    (t : Spec.Transaction) (input : Spec.Input) (spent : Spec.Output × Witness)
    (raw : List UInt8) : Prop :=
  let w := spent.2
  let path := accountPath w.path.account ++ [if w.path.change then 1 else 0, w.path.index]
  let digest := signedDigest t input spent
  (∃ j, (w.script.drop (2 + 34 * j)).take 33 = w.point ∧ w.script[1 + 34 * j]? = some 33) ∧
  Spec.Secp256k1.Signed w.point digest raw ∧
  ∃ derived secret pk msg sigBytes, Spec.Bip32.derive master path = some derived ∧
    Spec.Secp256k1.publicKey derived.k = some w.point ∧ number secret = derived.k ∧
    bytes pk.val = w.point ∧ bytes msg.val = digest ∧ bytes sigBytes.val = raw ∧
    inst.sign c secret msg = ok (some sigBytes) ∧ inst.verify c pk msg sigBytes = ok true

end Meaning.Shared
