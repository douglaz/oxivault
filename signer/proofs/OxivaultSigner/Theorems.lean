import OxivaultSigner.Proofs.MessageReview
import OxivaultSigner.Proofs.DescriptorReader
import OxivaultSigner.Proofs.SharedPages
import OxivaultSigner.Proofs.SharedAcceptance
import OxivaultSigner.Proofs.SharedHistory
import OxivaultSigner.Proofs.SharedInput
import OxivaultSigner.Proofs.SharedAccount
import OxivaultSigner.Proofs.SharedScript
import OxivaultSigner.Meaning.Shared
import OxivaultSigner.Proofs.Foundations
import OxivaultSigner.Proofs.SharedApi
import OxivaultSigner.Proofs.Approval
import OxivaultSigner.Proofs.SharedBinding

/-!
# What is proven about the Rust code

`core_rs` is the translated Rust. `Spec` says what should be true, and `Meaning` reads a Rust value
as the thing it stands for. `call = ok value` says that the Rust call comes back with that value.
A call that panics, overflows or never ends has no such value.

Rust gives no way to make a `Psbt`, a `Review`, a `Session` or a `SigningRequest` except by the calls
named in these theorems, because their fields are private. The joined statements are `x3_signed_file` and
`Shared.s6_signed_after_approvals`.
-/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal)
open core_rs.psbt (Psbt)
open core_rs.unsigned (UnsignedTransaction)
open core_rs.derive (KeyPath PrivateKey Master)
open core_rs.keys (WalletKey)
open core_rs.signed (Signature)
open core_rs.review (Review SigningRequest Decision Shown Destination ToSign)
open core_rs (session.Key)
open core_rs.session (Session)
open core_rs.joining (Joiner)
open core_rs.splitting (Splitter)
open core.result.Result (Ok Err)

namespace Theorems

/-! ## G1. Single-key Taproot, by private derivation (BIP-341) -/

theorem g1_tagged_hash (tag message : Slice U8) :
    ∃ h, core_rs.taproot.tagged_hash tag message = ok h ∧
      Meaning.bytes h.val = Spec.Taproot.taggedHash (Meaning.bytes tag.val) (Meaning.bytes message.val) :=
  Proofs.comes_back (Proofs.Taproot.tagged_hash_spec tag message)

theorem g1_tweak {C : Type} {inst : core_rs.curve.Curve C} {curve : C}
    (laws : Meaning.CurveLaws inst curve) (secret : Array U8 32#usize) :
    ∃ q, core_rs.taproot.tweak_secret inst curve secret = ok q ∧
      q.map Meaning.number = Spec.Taproot.tweakSecret (Meaning.number secret) :=
  Proofs.comes_back (Proofs.Taproot.tweak_secret_spec laws secret)

/-- Includes invalid keys. Success gives exactly OP_1, the push length and x(Q). -/
theorem g1_script {C : Type} {inst : core_rs.curve.Curve C} {curve : C}
    (laws : Meaning.CurveLaws inst curve) (secret : Array U8 32#usize) :
    ∃ s, core_rs.taproot.taproot_script inst curve secret = ok s ∧
      s.map (fun a => Meaning.bytes a.val) = Spec.Taproot.script (Meaning.number secret) :=
  Proofs.comes_back (Proofs.Taproot.script_spec laws secret)

/-! H1, H2, P1, A1, R1, K1, Dice D1–D3, Q1 and Q2 are in `Proofs/Foundations.lean`. -/

variable (file : Slice U8)
section

/-! ## K2. From a seed to the keys

`inst` and `curve` are any implementation of the curve that keeps the laws. "The key at a path" is what
BIP-32 derives from the master key of these words, and nothing where BIP-32 calls a number invalid. -/

section
variable {C : Type} {inst : core_rs.curve.Curve C} {curve : C}

/-- What the words and the passphrase lead to: the master key of BIP-32, from the seed of BIP-39. -/
def masterOf (words passphrase : Slice U8) : Option Spec.Bip32.PrivateKey :=
  Spec.Bip32.master
    (Spec.Bip39.seed (Meaning.bytes words.val) (Meaning.bytes passphrase.val))

/-- Allowed words give their master key and its fingerprint. A refusal means that the words or the
passphrase are not allowed, or that the master key is invalid. -/
theorem k2_master (laws : Meaning.CurveLaws inst curve) (words passphrase : Slice U8) :
    ∃ answer, Master.from_words inst curve words passphrase = ok answer ∧
      match answer with
      | Ok master => Spec.Bip39.IsSentence (Meaning.bytes words.val) ∧
          Spec.Bip39.Printable (Meaning.bytes passphrase.val) ∧
          ∃ m K, masterOf words passphrase = some m ∧ Spec.Secp256k1.publicKey m.k = some K ∧
            ∃ f, Master.impl.fingerprint master = ok f ∧
              Meaning.bytes f.val = Spec.Bip32.fingerprint K
      | Err _ => ¬ (Spec.Bip39.IsSentence (Meaning.bytes words.val) ∧
          Spec.Bip39.Printable (Meaning.bytes passphrase.val)) ∨
          ∀ m, masterOf words passphrase = some m → Spec.Secp256k1.publicKey m.k = none := by
  obtain ⟨ answer, e, h ⟩ := Proofs.comes_back (Proofs.Derive.from_words_spec laws words passphrase)
  refine ⟨ answer, e, ?_ ⟩
  rcases answer with master | _
  · obtain ⟨ h1, h2, m, h3, -, -, K, h4, h5 ⟩ := h
    exact ⟨ h1, h2, m, K, h3, h4, _, rfl, h5 ⟩
  · exact h

/-- K3. Two wallets are called the same exactly if their words and passphrases lead to one master key, with
its chain code. Then every key of them is the same. -/
theorem k3_same (laws : Meaning.CurveLaws inst curve) (words passphrase words' passphrase' : Slice U8)
    (a b : Master) (made : Master.from_words inst curve words passphrase = ok (Ok a))
    (made' : Master.from_words inst curve words' passphrase' = ok (Ok b)) :
    ∃ same, Master.same a b = ok same ∧
      (same = true ↔ masterOf words passphrase = masterOf words' passphrase') := by
  obtain ⟨ -, -, m, h, is ⟩ := of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  obtain ⟨ -, -, m', h', is' ⟩ := of_ok (Proofs.Derive.from_words_spec laws words' passphrase') made'
  obtain ⟨ same, e, iff ⟩ := Proofs.comes_back (Proofs.Derive.same_spec a b m m' is is')
  exact ⟨ same, e, by rw [iff, masterOf, masterOf, h, h', Option.some.injEq] ⟩

/-- Each key that comes from these words is the one of BIP-32 at its path, and so is its public key.
A refusal means that the path is outside BIP-84 and BIP-86, or that there is no valid key at it. -/
theorem k2_keys (laws : Meaning.CurveLaws inst curve) (words passphrase : Slice U8)
    (master : Master) (made : Master.from_words inst curve words passphrase = ok (Ok master))
    (path : KeyPath) :
    ∃ m answer, masterOf words passphrase = some m ∧
      Master.impl.key inst master curve path = ok answer ∧
      match answer with
      | Ok key => (Meaning.path path).Valid ∧
          Spec.Bip32.derive m (Meaning.path path).numbers = some (Meaning.privateKey key) ∧
          ∃ answer, PrivateKey.public_key inst key curve = ok answer ∧
            match answer with
            | Ok K => Spec.Secp256k1.publicKey (Meaning.privateKey key).k = some (Meaning.bytes K.val)
            | Err _ => Spec.Secp256k1.publicKey (Meaning.privateKey key).k = none
      | Err _ => ¬ (Meaning.path path).Valid ∨
          Spec.Bip32.derive m (Meaning.path path).numbers = none := by
  obtain ⟨ -, -, m, h, is ⟩ := of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  obtain ⟨ answer, e, h' ⟩ := Proofs.comes_back (Proofs.Derive.key_spec laws master m is path)
  refine ⟨ m, answer, h, e, ?_ ⟩
  rcases answer with key | _
  · exact ⟨ h'.1, h'.2.2, Proofs.comes_back (Proofs.Derive.public_key_spec laws key.secret) ⟩
  · exact h'

end

/-- The laws do not contradict each other: some library keeps them. So the theorems that assume them
are about something. The library here is the specification itself, which signs whenever there is a
signature. It cannot be run. -/
theorem curve_laws_can_hold :
    ∃ (C : Type) (inst : core_rs.curve.Curve C) (curve : C), Meaning.CurveLaws inst curve :=
  ⟨ Unit, Proofs.Laws.library, (), Proofs.Laws.library_laws ⟩

/-! ## One run up to the review

From here on, the theorems are about a wallet of seed words. `Spec.walletOf master` is the
wallet of a master key: it has the key of BIP-32 at each path. No key comes from the caller. -/

section
variable {C : Type} (inst : core_rs.curve.Curve C) (curve : C)

/-- Some words with this master key and the bytes of a file have led to this review. -/
def Reviews (master : Spec.Bip32.PrivateKey) (review : Review) : Prop :=
  ∃ words passphrase wallet psbt space after, masterOf words passphrase = some master ∧
    Master.from_words inst curve words passphrase = ok (Ok wallet) ∧
    Psbt.parse file = ok (Ok psbt) ∧
    Review.new inst curve wallet psbt space = ok (Ok review, after)

variable {inst curve} {master : Spec.Bip32.PrivateKey}

variable {file} in
theorem parsed {psbt : Psbt} (h : Psbt.parse file = ok (Ok psbt)) :
    ∃ p t, Proofs.IsFile psbt p t ∧ p.bytes = Meaning.bytes file.val :=
  by simpa using of_ok (Proofs.psbt_parse_spec file) h

variable {file} in
theorem reviewed (laws : Meaning.CurveLaws inst curve) {review : Review}
    (h : Reviews file inst curve master review) :
    ∃ p t spent destinations,
      Proofs.Claims.Ours review (Meaning.bytes file.val) master p t spent destinations := by
  obtain ⟨ words, passphrase, wallet, psbt, space, after, leads, made, read, h ⟩ := h
  obtain ⟨ -, -, m, leads', is ⟩ := of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  obtain rfl := Option.some.inj (leads.symm.trans leads')
  obtain ⟨ p, t, is_file, e ⟩ := parsed read
  obtain ⟨ spent, ds, h ⟩ :=
    of_ok (Proofs.Claims.new_spec laws wallet master is psbt _ p t is_file e space) h
  exact ⟨ p, t, spent, ds, h ⟩

theorem output_count_is (review : Review) :
    Review.output_count review = ok review.file.transaction.output_count := by
  simp [Review.output_count, Psbt.impl.transaction, UnsignedTransaction.impl.output_count]

theorem input_count_is (request : SigningRequest) :
    SigningRequest.input_count request = ok request.file.transaction.input_count := by
  simp [SigningRequest.input_count, Psbt.impl.transaction, UnsignedTransaction.impl.input_count]

theorem approved {review : Review} {request : SigningRequest} {decision : Decision}
    (h : Review.decide review decision = ok (Ok request)) :
    decision = .Approve ∧ request = { file := review.file, wallet := review.wallet, hashes := review.hashes } := by
  cases decision <;> simp_all [Review.decide]

/-! ## T3. Nothing valid is refused -/

/-- With room for one key for each input and output, a review comes back exactly when the file is one
that may be reviewed. -/
theorem t3_review (laws : Meaning.CurveLaws inst curve) (words passphrase : Slice U8)
    (leads : masterOf words passphrase = some master) (wallet : Master)
    (made : Master.from_words inst curve words passphrase = ok (Ok wallet))
    (space : Slice WalletKey) (room : ∀ p t, Spec.EncodesPsbt (Meaning.bytes file.val) p t →
      t.inputs.length + t.outputs.length ≤ space.val.length) :
    (∃ psbt review after, Psbt.parse file = ok (Ok psbt) ∧
      Review.new inst curve wallet psbt space = ok (Ok review, after)) ↔
    ∃ p t spent destinations,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations := by
  constructor
  · rintro ⟨ psbt, review, after, read, h ⟩
    obtain ⟨ p, t, spent, ds, h ⟩ :=
      reviewed laws ⟨ words, passphrase, wallet, psbt, space, after, leads, made, read, h ⟩
    exact ⟨ p, t, spent, ds, h.reviewable ⟩
  · rintro ⟨ p, t, spent, ds, h ⟩
    obtain ⟨ psbt, read ⟩ := p1_complete file p t h.encoded h.small
    obtain ⟨ p', t', is_file, e ⟩ := parsed read
    obtain ⟨ rfl, rfl ⟩ := Proofs.psbt_unique h.encoded ⟨ is_file.valid, e ⟩
    obtain ⟨ -, -, m, leads', is ⟩ :=
      of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
    obtain rfl := Option.some.inj (leads.symm.trans leads')
    obtain ⟨ ⟨ r, after ⟩, made, h' ⟩ :=
      Proofs.comes_back (Proofs.Claims.new_spec laws wallet master is psbt _ p t is_file e space)
    rcases r with review | refusal
    · exact ⟨ psbt, review, after, read, made ⟩
    · rcases h' with h' | h'
      · exact absurd (room p t h.encoded) (Nat.not_le.mpr h')
      · exact absurd h (h' spent ds)

/-! ## What a review shows, and what a request says -/

/-- `shown` tells the user the truth about the output `o`, whose map in the file is `m`. The inputs
spend from the keys at the paths in `used`. -/
structure Tells (w : Spec.Wallet) (used : List Spec.KeyPath) (m : Spec.Map) (o : Spec.Output)
    (shown : Shown) : Prop where
  /-- T6. The exact amount. -/
  amount : shown.amount.val = o.amount
  /-- O1, L1, A1. Change is change, an address is the address of the script, and data is data. -/
  destination : Spec.GoesTo w used m o (Meaning.destination shown.destination)
  /-- The text of an address can be read. -/
  text : ∀ text, shown.destination = .Address text ∨
      (∃ path, shown.destination = .OwnAddress path text) →
    ∃ bytes, core_rs.address.Text.as_bytes text = ok bytes ∧
      Meaning.bytes bytes.val = Meaning.text text

/-- `toSign` says what to sign for `input`, whose map in the file is `m` and which spends `o`: the
digest of BIP-143 for P2WPKH or BIP-341 for the key path, including all spent outputs. -/
structure Commits (w : Spec.Wallet) (t : Spec.Transaction) (m : Spec.Map) (input : Spec.Input)
    (coins : List Spec.Output) (index : Nat) (o : Spec.Output) (toSign : ToSign) : Prop where
  own : Spec.SpendsOwn w m input o (Meaning.key toSign.key)
  digest : Meaning.bytes toSign.digest.val =
    if toSign.key.path.taproot then t.tapDigest coins index else
    t.digest input (Spec.hash160 (Meaning.bytes toSign.key.public_key.val)) o.amount

section
variable {file} {review : Review} {p : Spec.Psbt} {t : Spec.Transaction}
  {spent : List (Spec.Output × Spec.Key)} {destinations : List Spec.Destination}

theorem shows
    (h : Proofs.Claims.Ours review (Meaning.bytes file.val) master p t spent destinations)
    (i : Usize) :
    ∃ answer, Review.output review i = ok answer ∧
      match answer with
      | Ok shown => ∃ m o, p.outputs[i.val]? = some m ∧ t.outputs[i.val]? = some o ∧
          Tells (Spec.walletOf master) (spent.map (·.2.path)) m o shown
      | Err _ => t.outputs.length ≤ i.val := by
  obtain ⟨ answer, e, h' ⟩ :=
    Proofs.comes_back (Proofs.shown_of_reviewable h.is.file h.held h.is.limit i)
  refine ⟨ answer, e, ?_ ⟩
  rcases answer with shown | refusal
  · obtain ⟨ m, o, hm, ho, goes, amount, readable ⟩ := h'
    replace goes := Proofs.Claims.goesTo_same h.same (List.mem_of_getElem? hm) goes
    refine ⟨ m, o, hm, ho, amount, goes, fun text is_text => ?_ ⟩
    have : ∃ s, Proofs.Holds text s := by
      rcases is_text with e | ⟨ path, e ⟩ <;> rw [e] at readable <;> exact readable
    obtain ⟨ s, holds ⟩ := this
    obtain ⟨ bytes, e, h ⟩ := Proofs.comes_back (Proofs.as_bytes_spec text s holds)
    exact ⟨ bytes, e, h.trans (Proofs.holds_text holds).symm ⟩
  · exact h'

theorem commits
    (h : Proofs.Claims.Ours review (Meaning.bytes file.val) master p t spent destinations)
    (i : Usize) :
    ∃ answer, SigningRequest.to_sign { file := review.file, wallet := review.wallet, hashes := review.hashes } i =
        ok answer ∧
      match answer with
      | Ok toSign => ∃ m input o, p.inputs[i.val]? = some m ∧ t.inputs[i.val]? = some input ∧
          spent[i.val]? = some (o, Meaning.key toSign.key) ∧ Commits (Spec.walletOf master) t m input
            (spent.map (·.1)) i.val o toSign
      | Err _ => t.inputs.length ≤ i.val := by
  obtain ⟨ answer, e, h' ⟩ := Proofs.comes_back (Proofs.to_sign_spec h.is.file h.is.committed h.held i)
  refine ⟨ answer, e, ?_ ⟩
  rcases answer with toSign | refusal
  · obtain ⟨ m, input, o, hm, hi, hs, own, d ⟩ := h'
    have own := Proofs.Claims.spendsOwn_same h.same (List.mem_of_getElem? hm) own
    exact ⟨ m, input, o, hm, hi, hs, own, d ⟩
  · exact h'

end

/-! ## T4 to T6, for what the user sees, whether or not it is approved -/

/-- T4. The fee shown is the sum of the reviewed inputs minus all outputs. G3 gives the evidence. -/
theorem t4_fee (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    ∃ p t spent destinations fee,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations ∧
      Review.impl.fee review = ok fee ∧
      (fee.val : Int) = Spec.total (spent.map (·.1)) - Spec.total t.outputs := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  have := h.is.fee
  exact ⟨ p, t, spent, ds, _, h.reviewable, rfl, by omega ⟩

/-- Either all outpoints are checked against their transactions, or every
input requires a DEFAULT signature committing to the entire list. This
alternative is for the whole payment, never chosen per signature. -/
def FeeEvidence (p : Spec.Psbt) (t : Spec.Transaction) (spent : List (Spec.Output × Spec.Key)) : Prop :=
  List.Forall₂ (fun (m, input) (o, _) => ∃ prev,
    m.Has Spec.inNonWitnessUtxo (some prev) ∧ Spec.Spends input prev o)
    (p.inputs.zip t.inputs) spent ∨
  List.Forall₂ (fun _ (_, k) => k.path.taproot = true) (p.inputs.zip t.inputs) spent

theorem evidence {bytes w p t spent ds} (r : Spec.Reviewable bytes w p t spent ds) :
    FeeEvidence p t spent := by
  rcases r.funded with prev | tap
  · left
    apply Proofs.Claims.forall₂_of_mem r.spends
    rintro ⟨ m, input ⟩ mem ⟨ o, k ⟩ own
    obtain ⟨ v, has ⟩ := prev m (List.of_mem_zip mem).1
    rcases own.funding.1 with ⟨ tx, h, spends, - ⟩ | ⟨ h, - ⟩
    · exact ⟨ tx, h, spends ⟩
    · cases Proofs.has_unique h has
  · right
    apply Proofs.Claims.forall₂_of_mem r.spends
    rintro ⟨ m, input ⟩ mem ⟨ o, k ⟩ own
    obtain ⟨ v, has ⟩ := tap m (List.of_mem_zip mem).1
    have internal := own.owner.2.2.2.2.2
    unfold Spec.Map.Internal at internal
    cases eq : k.path.taproot
    · simp only [eq, Bool.false_eq_true, ite_false] at internal
      cases Proofs.has_unique internal has
    · exact eq

/-! ## Z1. A payment is never a proof of BIP-322

A file that asks for such a proof without the message in it is a payment of `Spec.Message.toSign`, and
the coin is the one of `Spec.Message.toSpend`, which is worth nothing. -/

/-- Another transaction than `toSpend`, with the same ID. Nobody can make one unless the double SHA-256
has a collision. -/
def SameIdAsToSpend (message challenge : List UInt8) : Prop :=
  ∃ other : Spec.Transaction, other.bytes ≠ (Spec.Message.toSpend message challenge).bytes ∧
    Spec.hash256 other.bytes = Spec.hash256 (Spec.Message.toSpend message challenge).bytes

/-- What both kinds of wallet share. Each row says what one input spends. -/
theorem spends_worth {K : Type} {rows : List (Spec.Map × Spec.Input)} {spent : List (Spec.Output × K)}
    (h : List.Forall₂ (fun (m, i) (o, _) => Spec.Funding m i o) rows spent) :
    ∀ s ∈ spent, 0 < s.1.amount := by
  induction h with
  | nil => simp
  | cons row _ ih => exact List.forall_mem_cons.mpr ⟨ row.2, ih ⟩

theorem spends_to_spend {m : Spec.Map} {o : Spec.Output} {message challenge : List UInt8}
    (small : challenge.length < 2 ^ 64) (previous : ∃ v, m.Has Spec.inNonWitnessUtxo (some v))
    (h : Spec.Funding m (Spec.Message.input (Spec.Message.toSpend message challenge).id) o) :
    SameIdAsToSpend message challenge := by
  obtain ⟨ ⟨ _, _, ⟨ t, e, id, at_0 ⟩, - ⟩ | ⟨ absent, - ⟩, worth ⟩ := h
  swap
  · obtain ⟨ _, has ⟩ := previous
    cases Proofs.has_unique absent has
  refine ⟨ t, fun same => ?_, id ⟩
  have fits : t.Fits := e.elim (·.1) fun ⟨ _, e ⟩ => e.1
  obtain rfl := Proofs.either_unique (.inl ⟨ fits, same ⟩)
    (.inl ⟨ by simp [Spec.Transaction.Fits, Spec.Message.toSpend, Spec.Input.Fits, Spec.Output.Fits,
      Spec.Message.commitment, Spec.Taproot.taggedHash]; omega, rfl ⟩)
  obtain rfl := Option.some.inj at_0
  exact absurd worth (by simp)

/-- Z1. Every coin of a payment that may be reviewed is worth something. -/
theorem z1_worth {bytes w p t spent ds} (r : Spec.Reviewable bytes w p t spent ds) :
    ∀ s ∈ spent, 0 < s.1.amount :=
  spends_worth (r.spends.imp fun _ _ own => own.funding)

/-- Z1. So no file may be reviewed for the transaction that BIP-322 signs, with the coin that its
definition gives. -/
theorem z1_no_proof {bytes w p id challenge key ds} :
    ¬ Spec.Reviewable bytes w p (Spec.Message.toSign id) [(⟨ 0, challenge ⟩, key)] ds :=
  fun r => Nat.lt_irrefl 0 (z1_worth r (⟨ 0, challenge ⟩, key) (by simp))

/-- Z1. If a file for that transaction may be reviewed at all, it gives another coin. For a SegWit key the
coin is the one of the previous transaction, and that needs a collision. For Taproot the signature
commits to the amount that the file gives, which is not the zero of BIP-322. -/
theorem z1_other_coin {bytes w p message challenge spent ds} (small : challenge.length < 2 ^ 64)
    (r : Spec.Reviewable bytes w p
      (Spec.Message.toSign (Spec.Message.toSpend message challenge).id) spent ds) :
    ∃ coin key, spent = [(coin, key)] ∧ 0 < coin.amount ∧
      (key.path.taproot = false → SameIdAsToSpend message challenge) := by
  have worth := z1_worth r
  have one := r.encoded.1.inputMaps
  have rows := r.spends
  have known := evidence r
  unfold FeeEvidence at known
  obtain ⟨ m, maps ⟩ := List.length_eq_one_iff.mp one
  simp only [maps, Spec.Message.toSign, List.zip_cons_cons, List.zip_nil_right] at rows known
  obtain - | ⟨ own, - | - ⟩ := rows
  rename_i coin
  refine ⟨ coin.1, coin.2, rfl, worth _ (by simp), fun segwit => ?_ ⟩
  rcases known with previous | tap
  · obtain - | ⟨ ⟨ v, has, - ⟩, - ⟩ := previous
    exact spends_to_spend small ⟨ v, has ⟩ own.funding
  · obtain - | ⟨ tap, - ⟩ := tap
    exact absurd (segwit.symm.trans tap) (by simp)

/-- G3. The reviewed fee and both BIP-341 commitments use the very same
spent outputs. G2 identifies the digest using them. This is conditional
on the actual spend satisfying those commitments when no transaction was supplied. -/
theorem g3_fee (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    ∃ p t spent ds fee,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent ds ∧
      Review.impl.fee review = ok fee ∧
      (fee.val : Int) = Spec.total (spent.map (·.1)) - Spec.total t.outputs ∧
      FeeEvidence p t spent ∧ Proofs.Committed review.hashes (spent.map (·.1)) := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  have := h.is.fee
  exact ⟨ p, t, spent, ds, _, h.reviewable, rfl, by omega, evidence h.reviewable, h.is.committed ⟩

/-- T5, O1. What is shown as change pays the BIP-84 or BIP-86 script of the wallet's key at that path, which is on
the change branch at an index below 100,000. L1 also bounds the gap from the inputs. -/
theorem o1_change (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) (i : Usize) (shown : Shown)
    (is_shown : Review.output review i = ok (Ok shown)) (path : KeyPath)
    (as_change : shown.destination = .Change path) :
    ∃ p t o, Spec.EncodesPsbt (Meaning.bytes file.val) p t ∧ t.outputs[i.val]? = some o ∧
      path.change = true ∧ path.index.val < 100000 ∧ path.index.val < 2 ^ 31 ∧ path.account.val < 2 ^ 31 ∧
      ∃ k K, Spec.Bip32.derive master (Meaning.path path).numbers = some k ∧
        Spec.Secp256k1.publicKey k.k = some K ∧
        Spec.spendingScript path.taproot k.k K = some o.script := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  obtain ⟨ answer, e, h' ⟩ := shows h i
  obtain rfl := Result.ok_injective (e.symm.trans is_shown)
  obtain ⟨ m, o, hm, ho, tells ⟩ := h'
  have goes := tells.destination
  rw [as_change] at goes
  obtain ⟨ key, ⟨ ⟨ k, K, derived, is_public, -, pays ⟩, valid, -, script, - ⟩, same_path, change ⟩ := goes
  rw [same_path] at derived valid pays
  rw [← script] at pays
  exact ⟨ p, t, o, h.reviewable.encoded, ho, change.1, change.2.2.1, valid.2, valid.1,
    k, K, derived, is_public, pays ⟩

/-- T5, O1. One false claim, and there is no review: whatever the file claims for this wallet about
an output is true. -/
theorem o1_no_false_claim (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    ∃ p t, Spec.EncodesPsbt (Meaning.bytes file.val) p t ∧
      ∀ (i : Nat) m o, p.outputs[i]? = some m → t.outputs[i]? = some o →
        ∃ key, (Spec.walletOf master).Owner m Spec.outBip32Derivation o.script key := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  refine ⟨ p, t, h.reviewable.encoded, fun i m o hm ho => ?_ ⟩
  obtain ⟨ d, -, goes ⟩ := Proofs.row_at h.reviewable.goesTo hm ho
  rcases d with q | ⟨ q, a ⟩ | a | a
  · obtain ⟨ k, owner, - ⟩ := goes; exact ⟨ _, owner ⟩
  · obtain ⟨ k, owner, - ⟩ := goes; exact ⟨ _, owner ⟩
  · exact ⟨ _, goes.1 ⟩
  · exact ⟨ _, goes.1 ⟩

/-- R2. An output to a receiving address with its wallet claim is reviewed as our own.
The path and text are exactly the ones at which the wallet receives. -/
theorem r2_own_output (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) (i : Usize) (shown : Shown)
    (is_shown : Review.output review i = ok (Ok shown))
    (p : Spec.Psbt) (t : Spec.Transaction) (m : Spec.Map) (o : Spec.Output)
    (encoded : Spec.EncodesPsbt (Meaning.bytes file.val) p t)
    (hm : p.outputs[i.val]? = some m) (ho : t.outputs[i.val]? = some o)
    (taproot : Bool) (account index : Nat) (text : List UInt8)
    (valid : (Spec.receivingPath taproot account index).Valid)
    (address : Spec.IsAddress o.script text)
    (claim : ∃ data, ⟨taproot, data,
        Spec.derivation (Spec.walletOf master).fingerprint (Spec.receivingPath taproot account index)⟩ ∈
      (Spec.walletOf master).claims m Spec.outBip32Derivation) :
    ∃ path t, shown.destination = .OwnAddress path t ∧
      Meaning.path path = Spec.receivingPath taproot account index ∧ Meaning.Reads t text := by
  obtain ⟨p', t', spent, ds, h⟩ := reviewed laws made
  obtain ⟨rfl, rfl⟩ := Proofs.psbt_unique h.reviewable.encoded encoded
  obtain ⟨answer, e, h'⟩ := shows h i
  obtain rfl := Result.ok_injective (e.symm.trans is_shown)
  obtain ⟨m', o', hm', ho', tells⟩ := h'
  obtain rfl := Option.some.inj (hm.symm.trans hm')
  obtain rfl := Option.some.inj (ho.symm.trans ho')
  obtain ⟨data, claim⟩ := claim
  have path_is : ∀ {k : Spec.Key},
      (Spec.walletOf master).Owner m Spec.outBip32Derivation o.script (some k) →
      k.path = Spec.receivingPath taproot account index := by
    rintro k ⟨-, vk, claims, -⟩
    rw [claims, List.mem_singleton, Spec.Claim.mk.injEq] at claim
    exact (Proofs.derivation_unique ⟨valid, rfl⟩ ⟨vk, claim.1.symm⟩ claim.2.2).symm
  have no_foreign : ¬ (Spec.walletOf master).Owner m Spec.outBip32Derivation o.script none := by
    intro h
    rw [h.1] at claim
    simp at claim
  have goes := tells.destination
  cases dest : shown.destination with
  | Change path =>
    rw [dest] at goes
    obtain ⟨k, owner, path, change⟩ := goes
    rw [← path, path_is owner] at change
    cases change.1
  | OwnAddress path t =>
    rw [dest] at goes
    obtain ⟨k, owner, path_eq, -, addr⟩ := goes
    refine ⟨path, t, rfl, path_eq.symm.trans (path_is owner), ?_⟩
    have same := Proofs.address_unique addr address
    rw [← same]
    exact tells.text t (.inr ⟨path, dest⟩)
  | Address _ | Data _ =>
    rw [dest] at goes
    exact False.elim (no_foreign goes.1)

/-- L1. What is shown as change is in the one account that all inputs use, on its change branch, and
below index 100,000 and at most 100 above their highest index. Every output of our own outside of that is shown as a payment
to ourselves, with its path and its address. -/
theorem l1_change_is_near (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    ∃ p t spent destinations,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations ∧
      let used := spent.map (·.2.path)
      ∀ i shown, Review.output review i = ok (Ok shown) →
        ∃ m o, p.outputs[i.val]? = some m ∧ t.outputs[i.val]? = some o ∧
          (∀ path, shown.destination = .Change path → Spec.MayBeChange used (Meaning.path path)) ∧
          ∀ key, (Spec.walletOf master).Owner m Spec.outBip32Derivation o.script (some key) →
            ¬ Spec.MayBeChange used key.path →
            ∃ path text, shown.destination = .OwnAddress path text ∧ Meaning.path path = key.path ∧
              Spec.IsAddress o.script (Meaning.text text) := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  refine ⟨ p, t, spent, ds, h.reviewable, fun i shown is_shown => ?_ ⟩
  obtain ⟨ answer, e, h' ⟩ := shows h i
  obtain rfl := Result.ok_injective (e.symm.trans is_shown)
  obtain ⟨ m, o, hm, ho, tells ⟩ := h'
  have goes := tells.destination
  refine ⟨ m, o, hm, ho, fun path as_change => ?_, fun key owner far => ?_ ⟩
  · rw [as_change] at goes
    obtain ⟨ -, -, -, near ⟩ := goes
    exact near
  · rcases kind : shown.destination with path | ⟨ path, text ⟩ | text | data <;> rw [kind] at goes
    · obtain ⟨ k, own, same_path, near ⟩ := goes
      rw [Option.some.inj (Proofs.owner_unique own owner)] at same_path
      exact absurd (same_path ▸ near) far
    · obtain ⟨ k, own, same_path, -, address ⟩ := goes
      rw [Option.some.inj (Proofs.owner_unique own owner)] at same_path
      exact ⟨ path, text, rfl, same_path.symm, address ⟩
    · exact absurd (Proofs.owner_unique goes.1 owner) (by simp)
    · exact absurd (Proofs.owner_unique goes.1 owner) (by simp)

/-- The three sums that the user is shown. With the change they are what the inputs spend. -/
structure Sums (review : Review) (t : Spec.Transaction) (spent : List (Spec.Output × Spec.Key))
    (destinations : List Spec.Destination) : Prop where
  /-- What goes to somebody else, with what is attached to data. -/
  others : ∃ n, Review.total_to_others review = ok n ∧
    n.val = Spec.totalTo Spec.Destination.isOther t.outputs destinations
  /-- What goes to our own addresses and is not change. -/
  ourselves : ∃ n, Review.total_to_ourselves review = ok n ∧
    n.val = Spec.totalTo Spec.Destination.isOwn t.outputs destinations
  /-- T4. The fee is what goes in, by the previous transactions, minus what comes out. -/
  fee : ∃ n, Review.impl.fee review = ok n ∧
    (n.val : Int) = Spec.total (spent.map (·.1)) - Spec.total t.outputs
  all : ∀ others ourselves fee, Review.total_to_others review = ok others →
    Review.total_to_ourselves review = ok ourselves → Review.impl.fee review = ok fee →
    others.val + ourselves.val + fee.val +
      Spec.totalTo Spec.Destination.isChange t.outputs destinations = Spec.total (spent.map (·.1))

theorem sums {review : Review} {p : Spec.Psbt} {t : Spec.Transaction}
    {spent : List (Spec.Output × Spec.Key)} {destinations : List Spec.Destination}
    (h : Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations)
    (is : Proofs.IsReview review p t spent destinations) : Sums review t spent destinations := by
  have := is.fee
  refine ⟨ ⟨ _, rfl, is.others ⟩, ⟨ _, rfl, is.ourselves ⟩, ⟨ _, rfl, by omega ⟩, ?_ ⟩
  intro _ _ _ e1 e2 e3
  obtain rfl := Result.ok_injective e1
  obtain rfl := Result.ok_injective e2
  obtain rfl := Result.ok_injective e3
  have parts := Proofs.total_parts (outputs := t.outputs) (ds := destinations) (by
    rw [← h.goesTo.length_eq, List.length_zip, h.encoded.1.outputMaps, Nat.min_self])
  rw [is.others, is.ourselves]
  omega

/-- T6. Every output is shown, and nothing else, and the sums are right. -/
theorem t6_nothing_hidden (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    ∃ p t spent destinations,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations ∧
      (∃ n, Review.output_count review = ok n ∧ n.val = t.outputs.length) ∧
      (∀ i, ∃ answer, Review.output review i = ok answer ∧
        match answer with
        | Ok shown => ∃ m o, p.outputs[i.val]? = some m ∧ t.outputs[i.val]? = some o ∧
            Tells (Spec.walletOf master) (spent.map (·.2.path)) m o shown
        | Err _ => t.outputs.length ≤ i.val) ∧
      Sums review t spent destinations := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  exact ⟨ p, t, spent, ds, h.reviewable,
    ⟨ _, output_count_is _, h.is.file.transaction.output_count ⟩, shows h,
    sums file h.reviewable h.is ⟩

/-! ## T7. Only what was approved

In Rust, `decide` is private to the core, and a session is the only one that calls it. So whoever uses
the core has no way to a request but the one of X3. The compiler checks this, not Lean. -/

/-- A rejected review gives no signing request. -/
theorem t7_rejected (review : Review) : Review.decide review .Reject = ok (Err .Rejected) := rfl

/-- A signing request comes from an approval. -/
theorem t7_approved (review : Review) (decision : Decision) (request : SigningRequest)
    (decided : Review.decide review decision = ok (Ok request)) : decision = .Approve :=
  (approved decided).1

/-! ## X1. The texts

Bytes are ASCII. `Spec/Texts.lean` says what the text of an amount and of a path is. An address is
shown in rows of 16 characters, in groups of four, and A1 says what its text is. -/

theorem x1_amount (satoshis : U64) : ∃ text, core_rs.texts.amount_text satoshis = ok text ∧
    Meaning.Reads text (Spec.amountText satoshis.val) := by
  obtain ⟨ text, e, h ⟩ := Proofs.comes_back (Proofs.amount_text_spec satoshis)
  exact ⟨ text, e, Proofs.Pages.holds_reads h ⟩

theorem x1_path (path : KeyPath) : ∃ text, core_rs.texts.path_text path = ok text ∧
    Meaning.Reads text (Spec.pathText (Meaning.path path)) := by
  obtain ⟨ text, e, h ⟩ := Proofs.comes_back (Proofs.path_text_spec path)
  exact ⟨ text, e, Proofs.Pages.holds_reads h ⟩

/-- Different amounts, paths, addresses and data have different texts on the pages. -/
theorem x1_different :
    Function.Injective Spec.amountText ∧ Function.Injective Spec.pathText ∧
    Function.Injective Spec.pathRows ∧ Function.Injective Spec.addressRows ∧
    Function.Injective Spec.dataRows :=
  ⟨ fun _ _ => Proofs.Pages.amountText_injective, fun _ _ => Proofs.Pages.pathText_injective,
    fun _ _ => Proofs.Pages.pathRows_injective, fun _ _ => Proofs.Pages.addressRows_injective,
    fun _ _ => Proofs.Pages.dataRows_injective ⟩

/-! ## X2. The pages

`Spec/Pages.lean` says which pages a review has: for each output its amount and its full address or
path, then the totals and the fee, then the warnings, and at the end the question. -/

/-- The session `s` is what `seen` has led to: the sessions since this file was put before the user,
the latest first. Rust gives no other way to a session, because its fields are private. -/
inductive Since (review : Review) : Session → List Session → Prop
  | new (s) : Session.new review = ok (Ok s) → Since review s [s]
  | load (old s) : Session.load old review = ok (Ok s) → Since review s [s]
  | press (s seen key s') : Since review s seen → Session.press s key = ok (.Reading s') →
      Since review s' (s' :: seen)

/-- A session stands at a page of what is `told`, and that is the page that it gives to the display. -/
structure Stands (s : Session) (told : Spec.Told) (n : Nat) (page : Spec.Page) : Prop where
  position : ∃ i, Session.impl.position s = ok i ∧ i.val = n
  is_there : told.pages[n]? = some page
  page : ∃ rust, Session.page s = ok (Ok rust) ∧ Meaning.Says rust page

theorem history {review : Review} {bytes : List UInt8} {p : Spec.Psbt} {t : Spec.Transaction}
    {spent : List (Spec.Output × Spec.Key)} {destinations : List Spec.Destination}
    (h : Proofs.Claims.Ours review bytes master p t spent destinations)
    {s : Session} {seen : List Session} (since : Since review s seen) :
    Proofs.Pages.History s seen review (Spec.tells t (spent.map (·.1)) destinations) := by
  induction since with
  | new s made => exact Proofs.Pages.history_new h.is h.held made
  | load old s made => exact Proofs.Pages.history_new h.is h.held made
  | press s seen key s' _ pressed ih => exact Proofs.Pages.history_press ih pressed

theorem stands {review : Review} {bytes : List UInt8} {p : Spec.Psbt} {t : Spec.Transaction}
    {spent : List (Spec.Output × Spec.Key)} {destinations : List Spec.Destination}
    (h : Proofs.Claims.Ours review bytes master p t spent destinations) {s : Session}
    (follows : Proofs.Pages.Follows s review (Spec.tells t (spent.map (·.1)) destinations)) :
    ∃ page, Stands s (Spec.tells t (spent.map (·.1)) destinations) s.position.val page := by
  obtain ⟨ _, e, rust, page, rfl, at_n, right ⟩ :=
    Proofs.comes_back (Proofs.Pages.session_page_spec h.is h.held follows)
  exact ⟨ page, ⟨ _, rfl, rfl ⟩, at_n, rust, e, right ⟩

/-- X2. A review can be put before the user. Whatever keys follow, the session knows how many pages
there are and stands at one of them, and each page fits: a title of at most 26 characters and at most
six rows of at most 21. -/
theorem x2_pages (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    ∃ p t spent destinations,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations ∧
      let told := Spec.tells t (spent.map (·.1)) destinations
      (∃ s, Session.new review = ok (Ok s) ∧ Session.impl.position s = ok 0#usize) ∧
      (∀ s seen, Since review s seen →
        (∃ count, Session.page_count s = ok count ∧ count.val = told.pages.length) ∧
        ∃ n page, Stands s told n page) ∧
      ∀ page ∈ told.pages, Proofs.Pages.Fits page := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  refine ⟨ p, t, spent, ds, h.reviewable, ?_, fun s seen since => ?_,
    Proofs.Pages.told_fits h.is h.held ⟩
  · obtain ⟨ _, e, s, rfl, first, - ⟩ := Proofs.comes_back (Proofs.Pages.new_session_spec h.is h.held)
    exact ⟨ s, e, congrArg ok (UScalar.eq_of_val_eq first) ⟩
  · have follows := (history h since).now
    obtain ⟨ page, stands ⟩ := stands h follows
    exact ⟨ ⟨ _, rfl, follows.count ⟩, _, page, stands ⟩

/-- X2. Nothing is missing: two files with the same pages tell the same, every amount, every address,
path and piece of data, in the same order, the totals, the fee, the effective lock and the longest delay in blocks. -/
theorem x2_nothing_missing (file file' : List UInt8) (w w' : Spec.Wallet) (p p' : Spec.Psbt)
    (t t' : Spec.Transaction) (spent spent' : List (Spec.Output × Spec.Key))
    (destinations destinations' : List Spec.Destination)
    (h : Spec.Reviewable file w p t spent destinations)
    (h' : Spec.Reviewable file' w' p' t' spent' destinations')
    (same : (Spec.tells t (spent.map (·.1)) destinations).pages =
      (Spec.tells t' (spent'.map (·.1)) destinations').pages) :
    Spec.tells t (spent.map (·.1)) destinations = Spec.tells t' (spent'.map (·.1)) destinations' ∧
      t.effectiveLock = t'.effectiveLock ∧ t.longestDelay = t'.longestDelay := by
  have equal := Proofs.Pages.pages_injective (Proofs.Pages.told_plain h) (Proofs.Pages.told_plain h') same
  exact ⟨ equal, congrArg Spec.Told.lockHeight equal, congrArg Spec.Told.delay equal ⟩

/-! ## X3. Approved means every page was put up

The session decides which page is current. X3 does not say that the display showed it, that the
characters were drawn as they should be, or that the user looked. -/

/-- Every page of what is `told` was current in one of the sessions `seen`. -/
def AllCurrent (told : Spec.Told) (seen : List Session) : Prop :=
  ∀ n page, told.pages[n]? = some page → ∃ s ∈ seen, Stands s told n page

theorem all_current {review : Review} {bytes : List UInt8} {p : Spec.Psbt} {t : Spec.Transaction}
    {spent : List (Spec.Output × Spec.Key)} {destinations : List Spec.Destination}
    (h : Proofs.Claims.Ours review bytes master p t spent destinations)
    {s : Session} {seen : List Session} (since : Since review s seen) {key : session.Key}
    {request : SigningRequest} (pressed : Session.press s key = ok (.Approved request)) :
    key = .Approve ∧ Review.decide review .Approve = ok (Ok request) ∧
      AllCurrent (Spec.tells t (spent.map (·.1)) destinations) seen := by
  have h' := history h since
  obtain ⟨ _, e, h3 ⟩ := Proofs.comes_back (Proofs.Pages.press_spec h'.now key)
  obtain rfl := Result.ok_injective (e.symm.trans pressed)
  obtain ⟨ approve, last, decided ⟩ := h3
  refine ⟨ approve, decided, fun n page at_n => ?_ ⟩
  obtain ⟨ lt, - ⟩ := List.getElem?_eq_some_iff.mp at_n
  obtain ⟨ s', mem, at_s ⟩ := h'.before n (by omega)
  obtain ⟨ page', stands ⟩ := stands h (h'.all s' mem)
  rw [at_s] at stands
  obtain rfl := Option.some.inj (stands.is_there.symm.trans at_n)
  exact ⟨ s', mem, stands ⟩

/-- X3. If a session gives a signing request, the last key was to approve, the request is for this
review, and every page of the review was current at least once since this file was put before the
user. -/
theorem x3_every_page (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) (s : Session) (seen : List Session)
    (since : Since review s seen) (key : session.Key) (request : SigningRequest)
    (pressed : Session.press s key = ok (.Approved request)) :
    key = .Approve ∧ Review.decide review .Approve = ok (Ok request) ∧
      ∃ p t spent destinations,
        Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations ∧
        AllCurrent (Spec.tells t (spent.map (·.1)) destinations) seen := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  obtain ⟨ approve, decided, all ⟩ := all_current h since pressed
  exact ⟨ approve, decided, p, t, spent, ds, h.reviewable, all ⟩

/-- The user can cancel on every page. -/
theorem x3_cancel (s : Session) : Session.press s .Cancel = ok .Cancelled := rfl

/-- And the user can approve: there is a way through all pages. -/
theorem x3_can_approve (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    ∃ s seen request, Since review s seen ∧ Session.press s .Approve = ok (.Approved request) := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  have reach (n : Nat) (lt : n < (Spec.tells t (spent.map (·.1)) ds).pages.length) :
      ∃ s seen, Since review s seen ∧ s.position.val = n := by
    induction n with
    | zero =>
      obtain ⟨ _, e, s, rfl, first, - ⟩ :=
        Proofs.comes_back (Proofs.Pages.new_session_spec h.is h.held)
      exact ⟨ s, [s], .new s e, first ⟩
    | succ n ih =>
      obtain ⟨ s, seen, since, at_n ⟩ := ih (by omega)
      obtain ⟨ _, e, s', rfl, next ⟩ :=
        Proofs.comes_back (Proofs.Pages.next_spec (history h since).now (by omega))
      exact ⟨ s', _, .press s seen _ s' since e, by omega ⟩
  have some_page := Proofs.Pages.some_page (Spec.tells t (spent.map (·.1)) ds)
  obtain ⟨ s, seen, since, last ⟩ := reach (_ - 1) (Nat.sub_lt some_page Nat.one_pos)
  obtain ⟨ _, e, request, rfl ⟩ :=
    Proofs.comes_back (Proofs.Pages.approve_spec (history h since).now (by omega))
  exact ⟨ s, seen, request, since, e ⟩

/-! ## D1. The digests -/

/-- G2. For any list of spent outputs and any input index, the two cached hashes
give the BIP-341 digest, including every amount and every serialized script. -/
theorem g2_tap_digest (tx : UnsignedTransaction) (index : U32)
    (hashes : core_rs.digest.SpentHashes) (t : Spec.Transaction) (st : Proofs.Stands tx t)
    (coins : List Spec.Output) (hc : Proofs.Committed hashes coins) :
    ∃ d, core_rs.digest.tap_digest tx index hashes = ok (Ok d) ∧
      Meaning.bytes d.val = t.tapDigest coins index.val := by
  obtain ⟨ _, e, d, rfl, hd ⟩ := Proofs.comes_back (Proofs.tap_digest_spec tx index hashes t st coins hc)
  exact ⟨ d, e, hd ⟩

/-- D1 and G2. Each approved input gets its own digest, by kind, using the
same ordered spent outputs that determined the fee. -/
theorem d1_digests (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) (decision : Decision)
    (request : SigningRequest) (decided : Review.decide review decision = ok (Ok request)) :
    ∃ p t spent destinations,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations ∧
      ∀ i, ∃ answer, SigningRequest.to_sign request i = ok answer ∧
        match answer with
        | Ok toSign => ∃ m input o, p.inputs[i.val]? = some m ∧ t.inputs[i.val]? = some input ∧
            spent[i.val]? = some (o, Meaning.key toSign.key) ∧ Commits (Spec.walletOf master) t m input
            (spent.map (·.1)) i.val o toSign
        | Err _ => t.inputs.length ≤ i.val := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  obtain ⟨ -, rfl ⟩ := approved decided
  exact ⟨ p, t, spent, ds, h.reviewable, commits h ⟩

/-! ## S1 and W1. The signed file

The caller lends `space` for the signatures and `out` for the file. A signature is r and s in 64 bytes
here. BIP-174 stores DER plus ALL, BIP-371 stores the 64 bytes unchanged. -/

/-- The bytes `written` are the approved file `p` with one more field in the map of each input: the
signature for it, under the key that owns what the input spends. Nothing else has changed, and this is
a valid file for the same transaction. Every signature has been checked. -/
structure IsSigned (inst : core_rs.curve.Curve C) (curve : C) (p : Spec.Psbt) (t : Spec.Transaction)
    (spent : List (Spec.Output × Spec.Key)) (signatures : List Spec.Raw)
    (written : List UInt8) : Prop where
  checked : Meaning.AllChecked inst curve t spent signatures
  encodes : Spec.EncodesPsbt written
    (p.sign (spent.map (·.2)) (signatures.map Spec.Raw.encode)) t

/-- W1. Signing gives such a file. There are three reasons to refuse. There is no room for one
signature for each input, or the curve library fails, and in both cases nothing has been written. Or all
signatures are good, but the file already has one for such a key, or the signed file does not fit. -/
theorem w1_signed_file (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) (decision : Decision)
    (request : SigningRequest) (decided : Review.decide review decision = ok (Ok request))
    (space : Slice Signature) (out : Slice U8) :
    ∃ p t spent destinations,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations ∧
      ∃ answer space' after,
        SigningRequest.sign inst request curve space out = ok (answer, space', after) ∧
        match answer with
        | Ok length => ∃ signatures, length.val ≤ after.val.length ∧
            IsSigned inst curve p t spent signatures ((Meaning.bytes after.val).take length.val)
        | Err _ => (after = out ∧
              (space.val.length < t.inputs.length ∨ Meaning.LibraryFails inst curve)) ∨
            ∃ signatures, Meaning.AllChecked inst curve t spent signatures ∧
              let owners := spent.map (·.2)
              let encoded := signatures.map Spec.Raw.encode
              ¬ (p.Signable owners encoded ∧
                (p.sign owners encoded).bytes.length ≤ out.val.length) := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  obtain ⟨ -, rfl ⟩ := approved decided
  obtain ⟨ ⟨ answer, space', after ⟩, e, length, h' ⟩ := Proofs.comes_back
    (Proofs.Signing.sign_spec (request := { file := review.file, wallet := review.wallet, hashes := review.hashes })
      laws h.is.file h.held h.is.committed h.same h.master space out)
  replace h := h.reviewable
  refine ⟨ p, t, spent, ds, h, answer, space', after, e, ?_ ⟩
  rcases answer with n | refusal
  · obtain ⟨ signatures, checked, signable, le, written ⟩ := h'
    refine ⟨ signatures, by rw [length]; exact le, checked, ?_, written.symm ⟩
    have rows := h.spends.length_eq
    rw [List.length_zip, h.encoded.1.inputMaps, Nat.min_self] at rows
    refine Proofs.signed_valid h.encoded.1 ?_ ?_ ?_ signable
    · rw [List.length_map, ← rows, h.encoded.1.inputMaps]
    · intro k hk
      obtain ⟨ ⟨ o, key ⟩, hr, rfl ⟩ := List.mem_map.mp hk
      obtain ⟨ i, lt, at_i ⟩ := List.getElem_of_mem hr
      have own := (List.forall₂_iff_get.mp h.spends).2 i (by simp [h.encoded.1.inputMaps]; omega) lt
      simp only [List.get_eq_getElem, at_i] at own
      obtain ⟨ k, P, -, is_public, origin, - ⟩ := own.owner.1
      intro legacy
      rw [origin, legacy]
      exact Proofs.Laws.publicKey_length _ _ is_public
    · intro d hd
      obtain ⟨ s, hs, rfl ⟩ := List.mem_map.mp hd
      exact Proofs.Signing.checked_length checked s hs
  · exact h'

/-- S1. The user has approved. And as soon as signing has changed a single byte of `out`, the verifier
has said yes to one signature for each input: for its BIP-143 or BIP-341 digest and the
public key that owns the output it spends. -/
theorem s1_checked_signatures (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) (decision : Decision)
    (request : SigningRequest) (decided : Review.decide review decision = ok (Ok request))
    (space space' : Slice Signature) (out after : Slice U8)
    (answer : core.result.Result Usize refusal.Refusal)
    (signs : SigningRequest.sign inst request curve space out = ok (answer, space', after))
    (released : after ≠ out ∨ ∃ length, answer = Ok length) :
    decision = .Approve ∧ ∃ p t spent destinations signatures,
      Spec.Reviewable (Meaning.bytes file.val) (Spec.walletOf master) p t spent destinations ∧
      Meaning.AllChecked inst curve t spent signatures := by
  obtain ⟨ p, t, spent, ds, h, answer', _, _, e, h' ⟩ :=
    w1_signed_file file laws review made decision request decided space out
  obtain ⟨ rfl, rfl, rfl ⟩ : answer' = answer ∧ _ = space' ∧ _ = after := by
    simpa using e.symm.trans signs
  refine ⟨ (approved decided).1, p, t, spent, ds, ?_ ⟩
  rcases answer' with n | refusal
  · obtain ⟨ signatures, -, signed ⟩ := h'
    exact ⟨ signatures, h, signed.checked ⟩
  · rcases h' with ⟨ same, - ⟩ | ⟨ signatures, checked, - ⟩
    · simp [same] at released
    · exact ⟨ signatures, h, checked ⟩

/-! ## B1. Files as QR codes

The texts of the codes, not their pictures: the drawing and the scanning are the business of others. So
is the compression, which one of the encodings uses. -/

/-- `Taken j texts`: since the joiner `j` was new or cleared, it has taken these texts, the last one
first. What it refused is not among them. -/
inductive Taken : Joiner → List (Slice U8) → Prop
  | new (j) : Joiner.new = ok j → Taken j []
  | clear (old j) : Joiner.clear old = ok j → Taken j []
  | take (j texts text j') : Taken j texts → Joiner.add j text = ok (Ok (), j') →
      Taken j' (text :: texts)
  | refuse (j texts text why j') : Taken j texts → Joiner.add j text = ok (Err why, j') → Taken j' texts

theorem given {j : Joiner} {texts : List (Slice U8)} (taken : Taken j texts) :
    ∃ parts, Proofs.Codes.Given j (texts.map fun t => Meaning.bytes t.val) parts := by
  induction taken with
  | new j h =>
    obtain ⟨ _, e, keeps ⟩ := Proofs.comes_back Proofs.Codes.new_joiner_spec
    obtain rfl := Result.ok_injective (e.symm.trans h)
    exact ⟨ _, Proofs.Codes.given_none keeps ⟩
  | clear old j h =>
    obtain ⟨ _, e, keeps ⟩ := Proofs.comes_back (Proofs.Codes.clear_spec old)
    obtain rfl := Result.ok_injective (e.symm.trans h)
    exact ⟨ _, Proofs.Codes.given_none keeps ⟩
  | take j texts text j' _ h ih => obtain ⟨ _, g ⟩ := ih; exact Proofs.Codes.given_add g h
  | refuse j texts text why j' _ h ih =>
    obtain ⟨ _, g ⟩ := ih
    rw [Proofs.Codes.given_refused g h]
    exact ⟨ _, g ⟩

/-- B1. If a joiner gives a file, then the texts that it took are one series of the specification for a
file that is cut into some blocks: each text of this series is there, and no other. The file is these
blocks, one after the other. So no part is missing, and no part has another encoding, another number of
parts or another file type. -/
theorem b1_joined (j : Joiner) (texts : List (Slice U8)) (taken : Taken j texts) (file : Slice U8)
    (joined : Joiner.joined j = ok (some file)) :
    ∃ encoding blocks, Spec.Blocks blocks ∧ Meaning.bytes file.val = blocks.flatten ∧
      Joiner.is_compressed j = ok (decide (encoding = Spec.Encoding.zlib)) ∧
      ∀ t, t ∈ texts.map (fun t => Meaning.bytes t.val) ↔
        t ∈ Spec.series encoding Spec.psbtType blocks := by
  obtain ⟨ parts, g ⟩ := given taken
  obtain ⟨ some, all, bytes ⟩ := of_ok (Proofs.Codes.joined_spec g.keeps) joined
  refine ⟨ Meaning.encoding j.encoding, Proofs.Codes.blocksOf j.total.val parts,
    Proofs.Codes.blocks_are g.keeps some all, bytes, ?_, fun t => ?_ ⟩
  · unfold Joiner.is_compressed
    cases j.encoding <;>
      simp [core_rs.bbqr.Encoding.Insts.CoreCmpPartialEqEncoding.eq,
        core_rs.bbqr.Encoding.read_discriminant, Meaning.encoding]
  · have len : (Proofs.Codes.blocksOf j.total.val parts).length = j.total.val := by
      simp [Proofs.Codes.blocksOf]
    rw [Proofs.Codes.mem_series, len]
    constructor
    · intro mem
      obtain ⟨ i, d, here, is ⟩ := g.of_text t mem
      exact ⟨ i, d, (Proofs.Codes.blocksOf_get all).mpr ⟨ g.keeps.within i d here, here ⟩, is ⟩
    · rintro ⟨ i, d, here, rfl ⟩
      exact g.of_part i d ((Proofs.Codes.blocksOf_get all).mp here).2

/-- B1. What a joiner refuses changes nothing. -/
theorem b1_refused (j : Joiner) (texts : List (Slice U8)) (taken : Taken j texts) (text : Slice U8)
    (why : refusal.Refusal) (j' : Joiner) (refused : Joiner.add j text = ok (Err why, j')) : j' = j :=
  let ⟨ _, g ⟩ := given taken
  Proofs.Codes.given_refused g refused

/-- `Wrote s i t`: `t` is what the splitter `s` wrote for the part at position `i`, into some memory. -/
def Wrote (s : Splitter) (i : Usize) (t : List UInt8) : Prop :=
  ∃ out length after, Splitter.part s i out = ok (Ok length, after) ∧
    t = (Meaning.bytes after.val).take length.val

/-- B1. The writer cuts the whole file into blocks, and writes the series of the specification for
them. No text is longer than what the code holds. -/
theorem b1_written (file : Slice U8) (letters : Usize)
    (s : Splitter) (made : Splitter.new file letters = ok (Ok s)) :
    ∃ blocks, Spec.Blocks blocks ∧ blocks.flatten = Meaning.bytes file.val ∧
      (∃ n, Splitter.impl.total s = ok n ∧ n.val = blocks.length) ∧
      ∀ i t, Wrote s i t → t.length ≤ letters.val ∧
        (Spec.series .base32 Spec.psbtType blocks)[i.val]? = some t := by
  obtain ⟨ rfl, f, most ⟩ := of_ok (Proofs.Codes.splitter_new_spec file letters) made
  refine ⟨ Proofs.Codes.cutFile s, Proofs.Codes.cutFile_blocks f,
    Proofs.Pages.cut_flatten _ f.pos _, ⟨ _, rfl, (Proofs.Codes.cutFile_length f).symm ⟩, ?_ ⟩
  rintro i t ⟨ out, length, after, wrote, rfl ⟩
  obtain ⟨ lt, le, -, text ⟩ := of_ok (Proofs.Codes.part_spec f most i out) wrote
  refine ⟨ by rw [List.length_take]; omega, ?_ ⟩
  rw [text, Spec.series, List.getElem?_mapIdx, (Proofs.Codes.cutFile_get f).mpr ⟨ lt, rfl ⟩]
  simp [Proofs.Codes.cutFile_length f]

/-- B1. Reading what the writer made gives the same file. The parts of a PSBT file may come in any order
and more than once. As long as only they come, each is taken, and as soon as every one was there, the
joiner has the file. The limit is the memory of the joiner, less one part. -/
theorem b1_round_trip (file : Slice U8) (letters : Usize) (s : Splitter)
    (made : Splitter.new file letters = ok (Ok s)) (fits : file.val.length + 2685 ≤ 262144)
    (j : Joiner) (texts : List (Slice U8)) (taken : Taken j texts)
    (from_writer : ∀ t ∈ texts, ∃ i, Wrote s i (Meaning.bytes t.val)) :
    (∀ i (text : Slice U8), Wrote s i (Meaning.bytes text.val) →
      ∃ j', Joiner.add j text = ok (Ok (), j')) ∧
    ((∀ i, i.val < s.total.val → ∃ t ∈ texts, Wrote s i (Meaning.bytes t.val)) →
      ∃ again, Joiner.joined j = ok (some again) ∧ Meaning.bytes again.val = Meaning.bytes file.val) := by
  obtain ⟨ rfl, f, most ⟩ := of_ok (Proofs.Codes.splitter_new_spec file letters) made
  obtain ⟨ parts, g ⟩ := given taken
  have wrote {i t} (h : Wrote s i t) : i.val < s.total.val ∧
      t = Spec.bbqrPart .base32 Spec.psbtType s.total.val i.val (Proofs.Codes.blockAt s i.val) := by
    obtain ⟨ out, length, after, h, rfl ⟩ := h
    obtain ⟨ lt, -, -, text ⟩ := of_ok (Proofs.Codes.part_spec f most i out) h
    exact ⟨ lt, text ⟩
  have in_series {i t} (h : Wrote s i t) : t ∈ Proofs.Codes.written s :=
    Proofs.Codes.mem_series.mpr ⟨ i.val, _, (Proofs.Codes.cutFile_get f).mpr ⟨ (wrote h).1, rfl ⟩,
      by rw [Proofs.Codes.cutFile_length f]; exact (wrote h).2 ⟩
  have all : ∀ t ∈ texts.map (fun t => Meaning.bytes t.val), t ∈ Proofs.Codes.written s := by
    intro t mem
    obtain ⟨ t', mem', rfl ⟩ := List.mem_map.mp mem
    obtain ⟨ i, h ⟩ := from_writer t' mem'
    exact in_series h
  constructor
  · intro i text h
    have room : s.total.val * s.size.val ≤ 262144 := by
      have := Nat.div_mul_le_self (s.file.val.length + s.size.val - 1) s.size.val
      rw [← f.total] at this
      have := f.room
      obtain ⟨ m, five ⟩ := f.five
      omega
    obtain ⟨ ⟨ r, j' ⟩, e, h ⟩ :=
      Proofs.comes_back (Proofs.Codes.series_accepted f most room g all text (in_series h))
    simp only at h
    subst h
    exact ⟨ j', e ⟩
  · intro each
    obtain ⟨ _, e, again, rfl, same ⟩ := Proofs.comes_back (Proofs.Codes.series_joined f g all (by
      intro t mem
      obtain ⟨ i, d, here, rfl ⟩ := Proofs.Codes.mem_series.mp mem
      obtain ⟨ lt, rfl ⟩ := (Proofs.Codes.cutFile_get f).mp here
      have few := f.few
      obtain ⟨ t, mem', h ⟩ := each (UScalar.ofNatCore i (by scalar_tac)) (by simpa using lt)
      have := (wrote h).2
      simp only [UScalar.ofNatCore_val_eq] at this
      rw [Proofs.Codes.cutFile_length f, ← this]
      exact List.mem_map_of_mem mem'))
    exact ⟨ again, e, same ⟩

/-! ## T1. No crash

Every public function comes back, for every input that Rust can pass to it. The hashes, the address
of a script, and reading a file are above: H1, H2, K1, K2, A1 and P1. -/

/-- The private keys that Rust can make. The fields of the type are private. -/
inductive Made {C : Type} (inst : core_rs.curve.Curve C) (curve : C) : PrivateKey → Prop
  | master (seed key) : PrivateKey.master inst curve seed = ok (Ok key) → Made inst curve key
  | child (parent i key) : Made inst curve parent →
      PrivateKey.child inst parent curve i = ok (Ok key) → Made inst curve key
  | coin (words passphrase master taproot key) :
      Master.from_words inst curve words passphrase = ok (Ok master) →
      Master.coin inst master curve taproot = ok (Ok key) → Made inst curve key
  | account (words passphrase master taproot i key) :
      Master.from_words inst curve words passphrase = ok (Ok master) →
      Master.account inst master curve taproot i = ok (Ok key) → Made inst curve key
  | path (words passphrase master path key) :
      Master.from_words inst curve words passphrase = ok (Ok master) →
      Master.impl.key inst master curve path = ok (Ok key) → Made inst curve key

theorem t1_private_keys {C : Type} {inst : core_rs.curve.Curve C} {curve : C}
    (laws : Meaning.CurveLaws inst curve) (seed : Slice U8) :
    Returns (PrivateKey.master inst curve seed) ∧ ∀ key, Made inst curve key →
      (∀ i, Returns (PrivateKey.child inst key curve i)) ∧
        Returns (PrivateKey.public_key inst key curve) ∧
        Returns (PrivateKey.fingerprint inst key curve) ∧
        Returns (PrivateKey.impl.chain_code key) := by
  refine ⟨ returns (Proofs.Derive.master_spec laws seed), fun key made => ?_ ⟩
  have valid : Proofs.Derive.Valid key := by
    induction made with
    | master seed key made => exact (of_ok (Proofs.Derive.master_spec laws seed) made).1
    | child parent i key _ made valid =>
      exact (of_ok (Proofs.Derive.child_spec laws parent valid i) made).1
    | coin words passphrase master taproot key from_words made =>
      obtain ⟨ -, -, m, -, is ⟩ :=
        of_ok (Proofs.Derive.from_words_spec laws words passphrase) from_words
      exact (of_ok (Proofs.Derive.coin_spec laws master m is taproot) made).1
    | account words passphrase master taproot i key from_words made =>
      obtain ⟨ -, -, m, -, is ⟩ :=
        of_ok (Proofs.Derive.from_words_spec laws words passphrase) from_words
      exact (of_ok (Proofs.Derive.account_spec laws master m is taproot i) made).2.1
    | path words passphrase master path key from_words made =>
      obtain ⟨ -, -, m, -, is ⟩ :=
        of_ok (Proofs.Derive.from_words_spec laws words passphrase) from_words
      exact (of_ok (Proofs.Derive.key_spec laws master m is path) made).2.1
  exact ⟨ fun i => returns (Proofs.Derive.child_spec laws key valid i),
    returns (Proofs.Derive.public_key_spec laws key.secret),
    returns (Proofs.Derive.fingerprint_spec laws key), ⟨ _, rfl ⟩ ⟩

theorem t1_account {C : Type} {inst : core_rs.curve.Curve C} {curve : C}
    (laws : Meaning.CurveLaws inst curve) (words passphrase : Slice U8) (master : Master)
    (made : Master.from_words inst curve words passphrase = ok (Ok master)) (taproot : Bool) (account : U32) :
    Returns (Master.account inst master curve taproot account) ∧ Returns (Master.coin inst master curve taproot) := by
  obtain ⟨ -, -, m, -, is ⟩ := of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  exact ⟨ returns (Proofs.Derive.account_spec laws master m is taproot account),
    returns (Proofs.Derive.coin_spec laws master m is taproot) ⟩

theorem t1_new (laws : Meaning.CurveLaws inst curve) (words passphrase : Slice U8)
    (wallet : Master) (made : Master.from_words inst curve words passphrase = ok (Ok wallet))
    (psbt : Psbt) (read : Psbt.parse file = ok (Ok psbt)) (space : Slice WalletKey) :
    Returns (Review.new inst curve wallet psbt space) := by
  obtain ⟨ -, -, m, -, is ⟩ := of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  obtain ⟨ p, t, is_file, e ⟩ := parsed read
  exact returns (Proofs.Claims.new_spec laws wallet m is psbt _ p t is_file e space)

theorem t1_review (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    Returns (Review.output_count review) ∧ (∀ i, Returns (Review.output review i)) ∧
      Returns (Review.impl.fee review) ∧ Returns (Review.total_to_others review) ∧
      Returns (Review.total_to_ourselves review) ∧
      ∀ decision, Returns (Review.decide review decision) := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  refine ⟨ ⟨ _, output_count_is _ ⟩, fun i => ?_, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩,
    by rintro (_ | _) <;> exact ⟨ _, rfl ⟩ ⟩
  obtain ⟨ answer, e, - ⟩ := shows h i
  exact ⟨ answer, e ⟩

theorem t1_session (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) :
    Returns (Session.new review) ∧ (∀ old, Returns (Session.load old review)) ∧
      ∀ s seen, Since review s seen → Returns (Session.impl.position s) ∧
        Returns (Session.page_count s) ∧ Returns (Session.page s) ∧
        ∀ key, Returns (Session.press s key) := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  have new := returns (Proofs.Pages.new_session_spec h.is h.held)
  refine ⟨ new, fun _ => new, fun s seen since => ?_ ⟩
  have follows := (history h since).now
  exact ⟨ ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, returns (Proofs.Pages.session_page_spec h.is h.held follows),
    fun key => returns (Proofs.Pages.press_spec follows key) ⟩

theorem t1_request (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) (decision : Decision)
    (request : SigningRequest) (decided : Review.decide review decision = ok (Ok request)) :
    Returns (SigningRequest.input_count request) ∧
      ∀ i, Returns (SigningRequest.to_sign request i) := by
  obtain ⟨ p, t, spent, ds, h ⟩ := reviewed laws made
  obtain ⟨ -, rfl ⟩ := approved decided
  refine ⟨ ⟨ _, input_count_is _ ⟩, fun i => ?_ ⟩
  obtain ⟨ answer, e, - ⟩ := commits h i
  exact ⟨ answer, e ⟩

theorem t1_sign (laws : Meaning.CurveLaws inst curve) (review : Review)
    (made : Reviews file inst curve master review) (decision : Decision)
    (request : SigningRequest) (decided : Review.decide review decision = ok (Ok request))
    (space : Slice Signature) (out : Slice U8) :
    Returns (SigningRequest.sign inst request curve space out) := by
  obtain ⟨ p, t, spent, ds, -, answer, space', after, e, - ⟩ :=
    w1_signed_file file laws review made decision request decided space out
  exact ⟨ _, e ⟩

theorem t1_joiner : Returns Joiner.new ∧ (∀ old, Returns (Joiner.clear old)) ∧
    ∀ j texts, Taken j texts → (∀ text, Returns (Joiner.add j text)) ∧ Returns (Joiner.impl.total j) ∧
      Returns (Joiner.missing j) ∧ Returns (Joiner.joined j) ∧ Returns (Joiner.is_compressed j) := by
  refine ⟨ returns Proofs.Codes.new_joiner_spec, fun old => returns (Proofs.Codes.clear_spec old), ?_ ⟩
  intro j texts taken
  obtain ⟨ parts, g ⟩ := given taken
  exact ⟨ fun text => returns (Proofs.Codes.add_spec g.keeps text), ⟨ _, rfl ⟩,
    returns (Proofs.Codes.missing_spec g.keeps), returns (Proofs.Codes.joined_spec g.keeps), ⟨ _, rfl ⟩ ⟩

/-- Whatever is written into the memory that a joiner lends, the joiner is then a cleared one: B1 holds
for what it takes from there on. -/
theorem t1_lend (old : Joiner) : ∃ memory back, Joiner.lend old = ok (memory, back) ∧
    ∀ written, ∃ cleared, Joiner.clear cleared = ok (back written) := by
  refine ⟨ old.bytes.to_slice, fun written => { old with
    bytes := old.bytes.from_slice written, seen := Array.repeat 1295#usize false,
    total := 0#usize, size := 0#usize, last := 0#usize }, ?_,
    fun written => ⟨ { old with bytes := old.bytes.from_slice written }, rfl ⟩ ⟩
  simp [Joiner.lend, Joiner.clear, Array.to_slice_mut, lift]

theorem t1_splitter (file : Slice U8) (letters : Usize) :
    Returns (Splitter.new file letters) ∧
      ∀ s, Splitter.new file letters = ok (Ok s) → Returns (Splitter.impl.total s) ∧
        ∀ i out, Returns (Splitter.part s i out) := by
  refine ⟨ returns (Proofs.Codes.splitter_new_spec file letters), fun s made => ?_ ⟩
  obtain ⟨ -, f, most ⟩ := of_ok (Proofs.Codes.splitter_new_spec file letters) made
  exact ⟨ ⟨ _, rfl ⟩, fun i out => returns (Proofs.Codes.part_spec f most i out) ⟩

/-- The copies and comparisons that `derive` adds. -/
theorem t1_derived (hashes : core_rs.digest.SpentHashes) (a b : refusal.Refusal) (i : core_rs.transactions.Input)
    (o : core_rs.transactions.Output) (p : Psbt) (u : UnsignedTransaction)
    (x : core_rs.address.Text) (k k' : KeyPath) (key : WalletKey) (w : core_rs.keys.Wallet)
    (s : Signature) (c : core_rs.change.Accounts) (l : core_rs.change.ChangeLimit)
    (private_key : PrivateKey) (master : Master) (shown : Shown) (d : Destination)
    (press : session.Key) (facts : core_rs.review.Facts) (topic : core_rs.pages.Topic)
    (en en' : core_rs.bbqr.Encoding) (header : core_rs.bbqr.Header) :
    Returns (core_rs.digest.SpentHashes.Insts.CoreCloneClone.clone hashes) ∧
      Returns (refusal.Refusal.Insts.CoreCloneClone.clone a) ∧
      Returns (refusal.Refusal.Insts.CoreCmpPartialEqRefusal.eq a b) ∧
      Returns (core_rs.transactions.Input.Insts.CoreCloneClone.clone i) ∧
      Returns (core_rs.transactions.Output.Insts.CoreCloneClone.clone o) ∧
      Returns (Psbt.Insts.CoreCloneClone.clone p) ∧
      Returns (UnsignedTransaction.Insts.CoreCloneClone.clone u) ∧
      Returns (core_rs.address.Text.Insts.CoreCloneClone.clone x) ∧
      Returns (KeyPath.Insts.CoreCloneClone.clone k) ∧
      Returns (KeyPath.Insts.CoreCmpPartialEqKeyPath.eq k k') ∧
      Returns (WalletKey.Insts.CoreCloneClone.clone key) ∧
      Returns (core_rs.keys.Wallet.Insts.CoreCloneClone.clone w) ∧
      Returns (Signature.Insts.CoreCloneClone.clone s) ∧
      Returns (core_rs.change.Accounts.Insts.CoreCloneClone.clone c) ∧
      Returns (core_rs.change.ChangeLimit.Insts.CoreCloneClone.clone l) ∧
      Returns (PrivateKey.Insts.CoreCloneClone.clone private_key) ∧
      Returns (Master.Insts.CoreCloneClone.clone master) ∧
      Returns (core_rs.review.Shown.Insts.CoreCloneClone.clone shown) ∧
      Returns (core_rs.review.Destination.Insts.CoreCloneClone.clone d) ∧
      Returns (core_rs.session.Key.Insts.CoreCloneClone.clone press) ∧
      Returns (core_rs.review.Facts.Insts.CoreCloneClone.clone facts) ∧
      Returns (core_rs.pages.Topic.Insts.CoreCloneClone.clone topic) ∧
      Returns (core_rs.bbqr.Encoding.Insts.CoreCloneClone.clone en) ∧
      Returns (core_rs.bbqr.Encoding.Insts.CoreCmpPartialEqEncoding.eq en en') ∧
      Returns (core_rs.bbqr.Header.Insts.CoreCloneClone.clone header) :=
  ⟨ ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩,
    ⟨ _, rfl ⟩, returns (Proofs.path_eq_spec k k'), ⟨ _, rfl ⟩, ⟨ _, rfl ⟩,
    ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩,
    ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩ ⟩

/-! ## E1. From the bytes of a file to digests

T8 of this core. It is about one run of the public functions: read the file, make
a review, read what it shows, approve it, and read what to sign. -/

/-- Everything that holds of such a run, for the one file `p`, the one transaction `t`, the outputs
`spent` with the keys they belong to, and the `destinations` that these bytes stand for. -/
structure Honest (master : Spec.Bip32.PrivateKey) (review : Review) (request : SigningRequest) (p : Spec.Psbt)
    (t : Spec.Transaction) (spent : List (Spec.Output × Spec.Key))
    (destinations : List Spec.Destination) : Prop where
  /-- P1, T2. The bytes are the file `p` for the transaction `t`, and they are no other. -/
  one_meaning : Spec.EncodesPsbt (Meaning.bytes file.val) p t
  /-- G3. The evidence for all amounts is checked as a whole. -/
  funding : FeeEvidence p t spent
  /-- Each output belongs to a key of the wallet, and none is spent twice. -/
  spends : List.Forall₂ (fun (m, input) (output, key) =>
    Spec.SpendsOwn (Spec.walletOf master) m input output key) (p.inputs.zip t.inputs) spent
  /-- No input asks for a delay in time. The longest one in blocks is on a page: X2. -/
  noTimeDelay : ∀ i ∈ t.inputs, i.NoTimeDelay
  heightOnly : t.effectiveLock < 500000000
  distinct : (t.inputs.map fun i => (i.txid, i.vout)).Nodup
  /-- T6. The user can ask for every output, and is told the truth about each. -/
  output_count : ∃ n, Review.output_count review = ok n ∧ n.val = t.outputs.length
  outputs : ∀ i, ∃ answer, Review.output review i = ok answer ∧
    match answer with
    | Ok shown => ∃ m o, p.outputs[i.val]? = some m ∧ t.outputs[i.val]? = some o ∧
        Tells (Spec.walletOf master) (spent.map (·.2.path)) m o shown
    | Err _ => t.outputs.length ≤ i.val
  /-- L1. The destinations, by the limits for change. -/
  goes_to : List.Forall₂ (fun (m, output) destination =>
    Spec.GoesTo (Spec.walletOf master) (spent.map (·.2.path)) m output destination)
    (p.outputs.zip t.outputs) destinations
  /-- T4, T6. The sums that the user is shown. -/
  sums : Sums review t spent destinations
  /-- T7, D1. What may be signed are the digests of this same transaction, one for each input. -/
  input_count : ∃ n, SigningRequest.input_count request = ok n ∧ n.val = t.inputs.length
  digests : ∀ i, ∃ answer, SigningRequest.to_sign request i = ok answer ∧
    match answer with
    | Ok toSign => ∃ m input o, p.inputs[i.val]? = some m ∧ t.inputs[i.val]? = some input ∧
        spent[i.val]? = some (o, Meaning.key toSign.key) ∧ Commits (Spec.walletOf master) t m input
            (spent.map (·.1)) i.val o toSign
    | Err _ => t.inputs.length ≤ i.val

theorem e1_end_to_end (laws : Meaning.CurveLaws inst curve) (words passphrase : Slice U8)
    (wallet : Master) (psbt : Psbt) (space after : Slice WalletKey) (review : Review)
    (decision : Decision) (request : SigningRequest)
    (made : Master.from_words inst curve words passphrase = ok (Ok wallet))
    (read : Psbt.parse file = ok (Ok psbt))
    (reviews : Review.new inst curve wallet psbt space = ok (Ok review, after))
    (decided : Review.decide review decision = ok (Ok request)) :
    decision = .Approve ∧ ∃ master, masterOf words passphrase = some master ∧
      ∃ p t spent destinations, Honest file master review request p t spent destinations := by
  obtain ⟨ -, -, master, leads, - ⟩ :=
    of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  obtain ⟨ p, t, spent, ds, h ⟩ :=
    reviewed laws ⟨ words, passphrase, wallet, psbt, space, after, leads, made, read, reviews ⟩
  obtain ⟨ rfl, rfl ⟩ := approved decided
  exact ⟨ rfl, master, leads, p, t, spent, ds, {
    one_meaning := h.reviewable.encoded
    funding := evidence h.reviewable
    spends := h.reviewable.spends
    noTimeDelay := h.reviewable.noTimeDelay
    heightOnly := h.reviewable.heightOnly
    distinct := h.reviewable.distinctInputs
    output_count := ⟨ _, output_count_is _, h.is.file.transaction.output_count ⟩
    outputs := shows h
    goes_to := h.reviewable.goesTo
    sums := sums file h.reviewable h.is
    input_count := ⟨ _, input_count_is _, h.is.file.transaction.input_count ⟩
    digests := commits h } ⟩

/-! ## E2. From seed words and a file to a signed file

It is about one run of the public functions: make the wallet from the words, read the
file, review it, approve it, and sign. The only assumption is that the curve library keeps the laws in
`Meaning/Curve.lean`. Nothing is assumed about any key, and nothing about the signatures it makes. -/

/-- If such a run gives a signed file, the user has approved it, and there is one file `p` with one
transaction `t` such that
* everything holds that E1 says about what the user was shown;
* each input spends an output of a key that BIP-32 derives from these words, at its path;
* the memory starts with this file and one signature for each input, all of them checked. -/
theorem e2_words_to_signed_file (laws : Meaning.CurveLaws inst curve) (words passphrase : Slice U8)
    (wallet : Master) (psbt : Psbt) (keys keys' : Slice WalletKey) (review : Review)
    (decision : Decision) (request : SigningRequest) (space space' : Slice Signature)
    (out after : Slice U8) (length : Usize)
    (made : Master.from_words inst curve words passphrase = ok (Ok wallet))
    (read : Psbt.parse file = ok (Ok psbt))
    (reviews : Review.new inst curve wallet psbt keys = ok (Ok review, keys'))
    (decided : Review.decide review decision = ok (Ok request))
    (signs : SigningRequest.sign inst request curve space out = ok (Ok length, space', after)) :
    decision = .Approve ∧ ∃ master, masterOf words passphrase = some master ∧
      ∃ p t spent destinations, Honest file master review request p t spent destinations ∧
        (∀ row ∈ spent, (Spec.walletOf master).HasKey row.2 ∧ row.1.script = row.2.script) ∧
        length.val ≤ after.val.length ∧
        ∃ signatures,
          IsSigned inst curve p t spent signatures ((Meaning.bytes after.val).take length.val) := by
  obtain ⟨ approve, master, leads, p, t, spent, ds, honest ⟩ := e1_end_to_end file laws words
    passphrase wallet psbt keys keys' review decision request made read reviews decided
  obtain ⟨ p', t', spent', ds', h', answer, _, _, e, signed ⟩ := w1_signed_file file laws review
    ⟨ words, passphrase, wallet, psbt, keys, keys', leads, made, read, reviews ⟩
    decision request decided space out
  obtain ⟨ rfl, rfl, rfl ⟩ : answer = Ok length ∧ _ = space' ∧ _ = after := by
    simpa using e.symm.trans signs
  obtain ⟨ rfl, rfl ⟩ := Proofs.psbt_unique h'.encoded honest.one_meaning
  obtain rfl : spent' = spent := by
    refine Proofs.rows_unique ?_ h'.spends honest.spends
    exact fun a b c g g' =>
      Prod.ext (Proofs.spendsOwn_unique g g').1 (Proofs.spendsOwn_unique g g').2
  obtain ⟨ signatures, le, signed ⟩ := signed
  refine ⟨ approve, master, leads, _, _, _, ds, honest, ?_, le, signatures, signed ⟩
  intro row mem
  obtain ⟨ i, lt, rfl ⟩ := List.getElem_of_mem mem
  have own := (List.forall₂_iff_get.mp honest.spends).2 i
    (by rw [honest.spends.length_eq]; exact lt) lt
  exact ⟨own.owner.1, own.owner.2.2.2.1⟩

/-- X3 and E2, the headline. If a session on this file ends with an approval and signing gives a file,
then every page was put up, and what these pages told is what has been signed: the pages are those of
the same transaction, the same amounts and the same destinations that the signatures are for. -/
theorem x3_signed_file (laws : Meaning.CurveLaws inst curve) (words passphrase : Slice U8)
    (wallet : Master) (psbt : Psbt) (keys keys' : Slice WalletKey) (review : Review)
    (s : Session) (seen : List Session) (key : session.Key) (request : SigningRequest)
    (space space' : Slice Signature) (out after : Slice U8) (length : Usize)
    (made : Master.from_words inst curve words passphrase = ok (Ok wallet))
    (read : Psbt.parse file = ok (Ok psbt))
    (reviews : Review.new inst curve wallet psbt keys = ok (Ok review, keys'))
    (since : Since review s seen) (pressed : Session.press s key = ok (.Approved request))
    (signs : SigningRequest.sign inst request curve space out = ok (Ok length, space', after)) :
    key = .Approve ∧ ∃ master, masterOf words passphrase = some master ∧
      ∃ p t spent destinations, Honest file master review request p t spent destinations ∧
        AllCurrent (Spec.tells t (spent.map (·.1)) destinations) seen ∧
        length.val ≤ after.val.length ∧
        ∃ signatures,
          IsSigned inst curve p t spent signatures ((Meaning.bytes after.val).take length.val) := by
  obtain ⟨ -, -, master, leads, - ⟩ :=
    of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  obtain ⟨ p, t, spent, ds, h ⟩ :=
    reviewed laws ⟨ words, passphrase, wallet, psbt, keys, keys', leads, made, read, reviews ⟩
  obtain ⟨ approve, decided, all ⟩ := all_current h since pressed
  obtain ⟨ -, master', leads', p', t', spent', ds', honest, -, le, signed ⟩ :=
    e2_words_to_signed_file file laws words passphrase wallet psbt keys keys' review .Approve request
      space space' out after length made read reviews decided signs
  obtain rfl := Option.some.inj (leads.symm.trans leads')
  obtain ⟨ rfl, rfl ⟩ := Proofs.psbt_unique h.reviewable.encoded honest.one_meaning
  obtain rfl : spent = spent' := by
    refine Proofs.rows_unique ?_ h.reviewable.spends honest.spends
    exact fun a b c g g' =>
      Prod.ext (Proofs.spendsOwn_unique g g').1 (Proofs.spendsOwn_unique g g').2
  obtain rfl : ds = ds' := by
    refine Proofs.rows_unique ?_ h.reviewable.goesTo honest.goes_to
    exact fun a b c g g' => Proofs.goesTo_unique g g'
  exact ⟨ approve, master, leads, _, _, _, _, honest, all, le, signed ⟩

end

end

end Theorems

/-! ## Shared wallets

S1 through S8 are proved below.
The list and payment histories start at the actual sessions returned by the constructors. -/

namespace Theorems.Shared
open core_rs shared_wallet shared_review
open Spec.Shared Meaning.Shared

variable {C : Type} (inst : curve.Curve C) (c : C)

/-- S1. For every slice the reader returns. Refusal means the grammar has no wallet.
Success gives its unique wallet, including the account interpretation of every origin. -/
def S1 : Prop := Meaning.CurveLaws inst c → ∀ text : Slice U8,
  descriptor.Descriptor.read inst c text ⦃ answer => match answer with
    | Ok d => ∃ w, read (Meaning.bytes text.val) = some w ∧ Represents d w
    | Err _ => read (Meaning.bytes text.val) = none ⦄

/-- S2. A session starts exactly for a decoded list with one matching master fingerprint,
whose point and chain code come from that master's stated BIP-48 account. -/
def S2 : Prop := Meaning.CurveLaws inst c → ∀ master m, Proofs.Derive.IsMaster master m →
  ∀ text : Slice U8, WalletSession.new inst c master text ⦃ answer => match answer with
    | Ok s => s.position.val = 0 ∧ s.wallet.master = master ∧
        ∃ w, read (Meaning.bytes text.val) = some w ∧ Bound s.wallet m w
    | Err _ => ¬ ∃ w own account, read (Meaning.bytes text.val) = some w ∧
        OwnSigner m w own account ⦄

/-- S3. Sort after both derivations. Refusal corresponds to an undefined script.
The program commits to all its bytes and the address encodes that program. -/
def S3 : Prop := Meaning.CurveLaws inst c → ∀ wallet m w, Bound wallet m w →
  ∀ i : U32, (∀ change, shared_script.SharedWallet.witness_script inst wallet c change i
    ⦃ answer => match answer with
      | Ok script => ∃ b program, shared_script.WitnessScript.impl.bytes script = ok b ∧
          witnessScript w change i.val = some (Meaning.bytes b.val) ∧
          shared_script.WitnessScript.program script = ok program ∧
          Meaning.bytes program.val = Spec.Shared.program (Meaning.bytes b.val) ∧
          ∃ signer child, w.signers[wallet.own.val]? = some signer ∧
            childAt signer.key change i.val = some child ∧
            child.point = Meaning.bytes script.own_key.val
      | Err _ => witnessScript w change i.val = none ⦄) ∧
    shared_script.SharedWallet.receiving_address inst wallet c i ⦃ answer => match answer with
      | Ok address => ∃ script text, witnessScript w false i.val = some script ∧
          Meaning.Reads address text ∧ Spec.IsAddress (program script) text
      | Err _ => witnessScript w false i.val = none ⦄

/-- S4. With one key slot per input and output, the accepted files are exactly the shared
payments. Every returned review shows their destinations, totals, fee and locks. -/
def S4 : Prop := Meaning.CurveLaws inst c → ∀ wallet m w, Bound wallet m w →
  ∀ signer, w.signers[wallet.own.val]? = some signer → ∀ file : Slice U8,
  ∀ space : Slice WalletKey, (∀ p t, Spec.EncodesPsbt (Meaning.bytes file.val) p t →
    t.inputs.length + t.outputs.length ≤ space.val.length) →
  let accepts := fun r => ∃ psbt after, Psbt.parse file = ok (Ok psbt) ∧
    SharedReview.new inst c wallet psbt space = ok (Ok r, after)
  let payment := Payment w wallet.own.val wallet.account.val signer (Meaning.bytes file.val)
  ((∃ r, accepts r) ↔ ∃ p t inputs ds, payment p t inputs ds) ∧
  ∀ r, accepts r → ∃ p t inputs ds, payment p t inputs ds ∧
    Shows r (Spec.tells t (inputs.map (·.1)) ds)

/-- S5. The file is this very PSBT with one checked BIP-143 signature per input. -/
def S5 (master : Spec.Bip32.PrivateKey) (p : Spec.Psbt) (t : Spec.Transaction)
    (inputs : List (Spec.Output × Witness)) (written : List UInt8) : Prop :=
  ∃ raw signed, SignedPayment p inputs raw signed ∧ written = signed.bytes ∧
    List.Forall₂ (fun (input, spent) sigBytes => Checked inst c master t input spent sigBytes)
      (t.inputs.zip inputs) raw

/-- S6. From the words, the list and the payment through both approval histories to the file.
Both approvals were on the last page. Every page of this list and payment was current,
and S5 holds for this master and the payment these pages describe. -/
def S6 : Prop := Meaning.CurveLaws inst c →
  ∀ (words passphrase text file : Slice U8) (master : Master)
    (first last : WalletSession) listSeen listKey wallet psbt keys afterKeys r
    (start finish : SharedPaymentSession) paySeen payKey request space afterSpace out after length,
    Master.from_words inst c words passphrase = ok (Ok master) →
    WalletSession.new inst c master text = ok (Ok first) →
    Walk listStep first last listSeen → WalletSession.press last listKey = ok (.Approved wallet) →
    Psbt.parse file = ok (Ok psbt) →
    SharedReview.new inst c wallet psbt keys = ok (Ok r, afterKeys) →
    SharedPaymentSession.new r = ok (Ok start) → Walk payStep start finish paySeen →
    SharedPaymentSession.press finish payKey = ok (.Approved request) →
    SharedSigningRequest.sign inst request c space out = ok (Ok length, afterSpace, after) →
    listKey = .Approve ∧ payKey = .Approve ∧ request.review = r ∧ wallet = first.wallet ∧
    ∃ m w signer p t inputs ds, masterOf words passphrase = some m ∧
      read (Meaning.bytes text.val) = some w ∧ Bound wallet m w ∧
      w.signers[wallet.own.val]? = some signer ∧ ListSeen w wallet.own.val last listSeen ∧
      Payment w wallet.own.val wallet.account.val signer (Meaning.bytes file.val) p t inputs ds ∧
      Shows r (Spec.tells t (inputs.map (·.1)) ds) ∧
      PaymentSeen w (Spec.tells t (inputs.map (·.1)) ds) finish paySeen ∧
      length.val ≤ after.val.length ∧
      S5 inst c m p t inputs ((Meaning.bytes after.val).take length.val)

/-- S2 reduces to S1. In particular the account checks do not remove any accepted origin
that names this master and its actual extended key. -/
theorem account_after_reader : S1 inst c → S2 inst c := by
  intro reader laws master m valid text
  obtain ⟨answer, parsed, result⟩ := Proofs.comes_back (reader laws text)
  rcases answer with d | e
  · obtain ⟨w, decoded, stands⟩ := result
    apply WP.spec_mono (Proofs.Shared.session_of_descriptor laws master m valid text d w parsed stands)
    rintro (s | e) h
    · exact ⟨h.1, h.2.1, w, decoded, h.2.2⟩
    · rintro ⟨other, i, a, same, own⟩
      obtain rfl := Option.some.inj (same.symm.trans decoded)
      exact h ⟨i, a, own⟩
  · unfold WalletSession.new
    rw [parsed]
    question_mark
    rintro ⟨w, _, _, same, _⟩
    rw [result] at same
    contradiction

/-- S1. This covers the complete descriptor text, including the checksum, extended
keys, origins, point validation, threshold and list bounds. -/
theorem s1_descriptor : S1 inst c := fun laws text => Proofs.Shared.descriptor_spec laws text

/-- S2. Both directions of account and list binding, starting from the original text. -/
theorem s2_session : S2 inst c := account_after_reader inst c (s1_descriptor inst c)

/-- S3 holds on every bound wallet, for both branches and every 32-bit index. -/
theorem s3_script_and_address : S3 inst c := by
  intro laws wallet m w h i
  exact ⟨fun change => Proofs.Shared.script_spec laws wallet m w h change i,
    Proofs.Shared.address_shared_spec laws wallet m w h i⟩

/-- S4. With enough slots, parsing and review accept exactly the specified payments.
A successful review gives every destination and the exact totals, fee and locks. -/
theorem s4_review : S4 inst c := by
  intro laws wallet m w bound signer named file space enough
  dsimp only
  have sound : ∀ r, (∃ psbt after, Psbt.parse file = ok (Ok psbt) ∧
      SharedReview.new inst c wallet psbt space = ok (Ok r, after)) →
      ∃ p t inputs ds, Payment w wallet.own.val wallet.account.val signer
        (Meaning.bytes file.val) p t inputs ds ∧ Shows r (Spec.tells t (inputs.map (·.1)) ds) := by
    rintro r ⟨psbt, after, decoded, reviewed⟩
    obtain ⟨p, t, h, bytes⟩ := parsed decoded
    obtain ⟨inputs, ds, checked⟩ := Proofs.Shared.review_sound laws bound named h reviewed
    exact ⟨p, t, inputs, ds, bytes ▸ checked.payment, checked.shows⟩
  refine ⟨⟨?_, ?_⟩, sound⟩
  · rintro ⟨r, accepted⟩
    obtain ⟨p, t, inputs, ds, pay, _⟩ := sound r accepted
    exact ⟨p, t, inputs, ds, pay⟩
  · rintro ⟨p, t, inputs, ds, pay⟩
    obtain ⟨psbt, read⟩ := p1_complete file p t pay.file pay.small
    obtain ⟨p', t', h, bytes⟩ := parsed read
    obtain ⟨rfl, rfl⟩ := Proofs.psbt_unique pay.file ⟨h.valid, bytes⟩
    obtain ⟨⟨answer, after⟩, reviewed, r, eq⟩ := Proofs.comes_back
      (Proofs.Shared.review_complete laws bound named h space (enough _ _ pay.file) pay)
    subst answer
    exact ⟨r, psbt, after, read, reviewed⟩

/-- S5. For a request with checked input slots, the call returns. On success the bytes
are the original file with exactly the device's checked signatures added. -/
theorem s5_signed_file (laws : Meaning.CurveLaws inst c) (request : SharedSigningRequest)
    {p t inputs master}
    (slots : Proofs.Shared.Slots request.review.facts.file request.review.facts.wallet.keys
      p t inputs request.review.account.val)
    (valid : Proofs.Derive.IsMaster request.review.facts.wallet.master master)
    (space : Slice signed.Signature) (out : Slice U8) :
    SharedSigningRequest.sign inst request c space out ⦃ r _ after => match r with
      | Ok n => n.val ≤ after.val.length ∧ S5 inst c master p t inputs
          ((Meaning.bytes after.val).take n.val)
      | Err _ => True ⦄ :=
  Proofs.Shared.signed_file laws request slots valid space out

/-- S6. Both approvals follow every required page. The checked signatures and the
unchanged fields belong to the payment those pages described. -/
theorem s6_signed_after_approvals : S6 inst c := by
  intro laws words passphrase text file master first last listSeen listKey wallet psbt keys
    afterKeys r start finish paySeen payKey request space afterSpace out after length
    made opened walked approved decoded reviewed started moved accepted signed
  obtain ⟨_, _, m, leads, valid⟩ :=
    of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  obtain ⟨zero, same, w, parsedList, bound⟩ :=
    of_ok (s2_session inst c laws master m valid text) opened
  obtain ⟨listKey, rfl, list⟩ := Proofs.Shared.list_history bound.list zero walked approved
  obtain ⟨payKey, rfl, lastPage, seen⟩ := Proofs.Shared.payment_history started moved accepted
  obtain ⟨p, t, h, bytes⟩ := parsed decoded
  obtain ⟨_, signer, _, _, named, _⟩ := bound.own
  have good : Proofs.Derive.IsMaster first.wallet.master m := same.symm ▸ valid
  obtain ⟨inputs, ds, checked⟩ := Proofs.Shared.review_sound laws bound named h reviewed
  have written := of_ok (s5_signed_file inst c laws request
    (p := p) (t := t) (inputs := inputs) (master := m)
    (by rw [checked.same, checked.account]; exact checked.slots)
    (by rw [checked.key]; exact good) space out) signed
  exact ⟨listKey, payKey, rfl, rfl, m, w, signer, p, t, inputs, ds, leads, parsedList, bound,
    named, list, bytes ▸ checked.payment, checked.shows,
    Proofs.Shared.all_pages checked started lastPage seen, written⟩

/-- S6 with a saved approval. There was a valid registration code for the named list,
the one-page confirmation was current on Yes, and every payment page was current. -/
theorem s6_signed_after_registration (laws : Meaning.CurveLaws inst c)
    (words passphrase approvalFile file : Slice U8) (master : Master)
    (saved : RegisteredSession) (page : RegisteredPage) listKey wallet psbt keys afterKeys r
    (start finish : SharedPaymentSession) paySeen payKey request space afterSpace out after length
    (made : Master.from_words inst c words passphrase = ok (Ok master))
    (opened : RegisteredSession.open inst c master approvalFile = ok (Ok (.Confirm saved)))
    (shown : RegisteredSession.page saved = ok page)
    (approved : RegisteredSession.press saved listKey = ok (.Approved wallet))
    (decoded : Psbt.parse file = ok (Ok psbt))
    (reviewed : SharedReview.new inst c wallet psbt keys = ok (Ok r, afterKeys))
    (started : SharedPaymentSession.new r = ok (Ok start))
    (moved : Walk payStep start finish paySeen)
    (accepted : SharedPaymentSession.press finish payKey = ok (.Approved request))
    (signed : SharedSigningRequest.sign inst request c space out = ok (Ok length, afterSpace, after)) :
    listKey = .Approve ∧ payKey = .Approve ∧ request.review = r ∧ wallet = saved.wallet ∧
    ∃ m record w signer p t inputs ds, masterOf words passphrase = some m ∧
      approval.read_approval approvalFile = ok (Ok record) ∧
      Encodes (Meaning.bytes record.descriptor.val) w ∧ Bound wallet m w ∧
      page.«name» = record.«name» ∧ ApprovalName (Meaning.bytes record.«name».val) ∧
      approvalCode m (Meaning.bytes record.«name».val) (approvalBody (Meaning.bytes record.descriptor.val)) =
        some (Meaning.bytes record.code.val) ∧
      page.required.val = w.required ∧ page.signers.val = w.signers.length ∧
      (∀ (i : Usize) entry, w.signers[i.val]? = some entry →
        ∃ fp, page.fingerprints.val[i.val]? = some fp ∧ Meaning.bytes fp.val = entry.fingerprint) ∧
      w.signers[wallet.own.val]? = some signer ∧
      Payment w wallet.own.val wallet.account.val signer (Meaning.bytes file.val) p t inputs ds ∧
      Shows r (Spec.tells t (inputs.map (·.1)) ds) ∧
      PaymentSeen w (Spec.tells t (inputs.map (·.1)) ds) finish paySeen ∧
      length.val ≤ after.val.length ∧
      S5 inst c m p t inputs ((Meaning.bytes after.val).take length.val) := by
  obtain ⟨_, _, m, leads, valid⟩ := of_ok (Proofs.Derive.from_words_spec laws words passphrase) made
  have checked : ∀ text : Slice U8, WalletSession.new inst c master text ⦃ answer =>
      match answer with
      | Ok s => s.wallet.master = master ∧ ∃ w, Encodes (Meaning.bytes text.val) w ∧ Bound s.wallet m w
      | Err _ => True ⦄ := by
    intro text
    apply WP.spec_mono (s2_session inst c laws master m valid text)
    rintro (s | _) h
    · exact h.2
    · trivial
  obtain ⟨same, record, w, readFile, namedApproval, printable, parsedList, bound, code⟩ :=
    of_ok (Proofs.Shared.registered_open laws master m valid checked approvalFile) opened
  obtain ⟨listKey, rfl⟩ := Proofs.Shared.registered_yes approved
  obtain ⟨displayed, required, count, fingerprints⟩ :=
    of_ok (Proofs.Shared.registered_page saved w bound.list) shown
  obtain ⟨payKey, rfl, lastPage, seen⟩ := Proofs.Shared.payment_history started moved accepted
  obtain ⟨p, t, h, bytes⟩ := parsed decoded
  obtain ⟨_, signer, _, _, named, _⟩ := bound.own
  have good : Proofs.Derive.IsMaster saved.wallet.master m := same.symm ▸ valid
  obtain ⟨inputs, ds, checked⟩ := Proofs.Shared.review_sound laws bound named h reviewed
  have written := of_ok (s5_signed_file inst c laws request
    (p := p) (t := t) (inputs := inputs) (master := m)
    (by rw [checked.same, checked.account]; exact checked.slots)
    (by rw [checked.key]; exact good) space out) signed
  exact ⟨listKey, payKey, rfl, rfl, m, record, w, signer, p, t, inputs, ds, leads, readFile, parsedList,
    bound, displayed.trans namedApproval, printable, code, required, count, fingerprints, named,
    bytes ▸ checked.payment, checked.shows, Proofs.Shared.all_pages checked started lastPage seen, written⟩

/-! ## S7 and S8. The money of a shared payment

S4 says which files are accepted and that their review shows `Spec.tells`. S7 says what that is
worth: the file has no second reading, every spent amount is taken from its previous transaction,
the sums add up without a remainder, and an output that the review keeps in the wallet pays the
script of the approved list and of no other. S8 says that neither the order of the signers in the
list nor the order of the inputs and outputs in the file changes any of it. -/

/-- The script of the approved list at one branch and index, behind its SHA-256: `sortedmulti`
with the list's threshold over the child of every signer. Each child is a compressed point, and
no two are equal. Whoever shows another threshold or another set of 33-byte keys for the same
script has two different scripts with one SHA-256, and the statement names both. That some two
byte strings have one SHA-256 is true of every hash, and would say nothing here. -/
def PaysList (w : Wallet) (script : List UInt8) (change : Bool) (index : Nat) : Prop :=
  ∃ kids, w.signers.mapM (fun signer => childAt signer.key change index) = some kids ∧
    (kids.map (·.point)).Nodup ∧ (∀ key ∈ kids.map (·.point), key.length = 33) ∧
    script = program (sortedScript w.required (kids.map (·.point))) ∧
    ∀ k keys, k ≤ 16 → (∀ key ∈ keys, key.length = 33) →
      script = program (sortedScript k keys) →
      (k = w.required ∧ keys.Perm (kids.map (·.point))) ∨
      (sortedScript k keys ≠ sortedScript w.required (kids.map (·.point)) ∧
        Spec.sha256 (sortedScript k keys) =
          Spec.sha256 (sortedScript w.required (kids.map (·.point))))

/-- What a row of the review says about its output, whose map in the file is `m`. Change and
our own addresses are those of the approved list at the path shown, in the device's account.
Anything else carries no claim for this device and is counted as leaving. -/
def Goes (w : Wallet) (account : Nat) (signer : Signer) (used : List Spec.KeyPath)
    (m : Spec.Map) (o : Spec.Output) : Spec.Destination → Prop
  | .change path => path.account = account ∧ path.taproot = false ∧
      PaysList w o.script path.change path.index ∧ Spec.MayBeChange used path
  | .own path text => path.account = account ∧ path.taproot = false ∧
      PaysList w o.script path.change path.index ∧ ¬ Spec.MayBeChange used path ∧
      Spec.IsAddress o.script text
  | .address text => Spec.claimsFor signer.fingerprint Spec.outBip32Derivation m = [] ∧
      Spec.IsAddress o.script text
  | .data bytes => Spec.claimsFor signer.fingerprint Spec.outBip32Derivation m = [] ∧
      o.script = 0x6a :: bytes

/-- Every input brings its whole previous transaction. The amount is the one of the output that
the outpoint names there, and that output belongs to the approved list. Unlike G3, this does not
depend on what a signature commits to. -/
def Evidence (w : Wallet) (p : Spec.Psbt) (t : Spec.Transaction)
    (inputs : List (Spec.Output × Witness)) : Prop :=
  List.Forall₂ (fun (m, input) (o, v) => ∃ previous,
      m.Has Spec.inNonWitnessUtxo (some previous) ∧ Spec.Spends input previous o ∧
      PaysList w o.script v.path.change v.path.index)
    (p.inputs.zip t.inputs) inputs

/-- S7. An accepted shared payment has exactly one reading. Its inputs are funded by their
previous transactions. What goes to others, to ourselves, to the fee and back as change is
together what the inputs spend, as natural numbers within the 21 million coins, so that no sum
of 64 bits wraps. Every row that the review shows is true of its output in the sense of `Goes`. -/
def S7 : Prop := Meaning.CurveLaws inst c → ∀ wallet m w, Bound wallet m w →
  ∀ signer, w.signers[wallet.own.val]? = some signer →
  ∀ (file : Slice U8) psbt space r after, Psbt.parse file = ok (Ok psbt) →
    SharedReview.new inst c wallet psbt space = ok (Ok r, after) →
  let payment := Payment w wallet.own.val wallet.account.val signer (Meaning.bytes file.val)
  ∃ p t inputs ds, payment p t inputs ds ∧ Shows r (Spec.tells t (inputs.map (·.1)) ds) ∧
    (∀ p' t' inputs' ds', payment p' t' inputs' ds' →
      p' = p ∧ t' = t ∧ inputs' = inputs ∧ ds' = ds) ∧
    Evidence w p t inputs ∧
    (∃ fee, SharedReview.fee r = ok fee ∧
      r.facts.to_others.val + r.facts.to_ourselves.val + fee.val +
        Spec.totalTo Spec.Destination.isChange t.outputs ds = Spec.total (inputs.map (·.1)) ∧
      Spec.total (inputs.map (·.1)) ≤ Spec.maxMoney) ∧
    ∀ i shown, SharedReview.output r i = ok (Ok shown) →
      ∃ m o, p.outputs[i.val]? = some m ∧ t.outputs[i.val]? = some o ∧
        shown.amount.val = o.amount ∧
        Goes w wallet.account.val signer (inputs.map (·.2.path)) m o
          (Meaning.destination shown.destination)

/-- S8. Two accepted files whose inputs and whose outputs are the same rows, each with its map,
in another order: both reviews spend the same outputs with the same keys, send every output to
the same destination, and show the same sums and the same fee. -/
def S8 : Prop := Meaning.CurveLaws inst c → ∀ wallet m w, Bound wallet m w →
  ∀ signer, w.signers[wallet.own.val]? = some signer →
  ∀ (file file' : Slice U8) psbt psbt' space space' r r' after after',
    Psbt.parse file = ok (Ok psbt) →
    SharedReview.new inst c wallet psbt space = ok (Ok r, after) →
    Psbt.parse file' = ok (Ok psbt') →
    SharedReview.new inst c wallet psbt' space' = ok (Ok r', after') →
  ∀ p t p' t', Spec.EncodesPsbt (Meaning.bytes file.val) p t →
    Spec.EncodesPsbt (Meaning.bytes file'.val) p' t' →
    (p.inputs.zip t.inputs).Perm (p'.inputs.zip t'.inputs) →
    (p.outputs.zip t.outputs).Perm (p'.outputs.zip t'.outputs) →
  ∃ (inputs : List (Spec.Output × Witness)) (ds : List Spec.Destination)
      (inputs' : List (Spec.Output × Witness)) (ds' : List Spec.Destination),
    Shows r (Spec.tells t (inputs.map (·.1)) ds) ∧
    Shows r' (Spec.tells t' (inputs'.map (·.1)) ds') ∧
    inputs.Perm inputs' ∧ (t.outputs.zip ds).Perm (t'.outputs.zip ds') ∧
    r.facts.to_others = r'.facts.to_others ∧ r.facts.to_ourselves = r'.facts.to_ourselves ∧
    SharedReview.fee r = SharedReview.fee r'

/-- The script of a valid list at a branch and index is that list's, and no other's. -/
theorem pays_list {w : Wallet} (valid : w.ValidList) {change : Bool} {index : Nat}
    {script : List UInt8} (h : witnessScript w change index = some script) :
    PaysList w (program script) change index := by
  obtain ⟨kids, made, nodup, rfl⟩ := Proofs.Shared.script_children h
  have length := Proofs.Shared.kids_length made
  refine ⟨kids, made, nodup, length, rfl, ?_⟩
  intro k keys small len same
  by_cases eq : sortedScript k keys = sortedScript w.required (kids.map (·.point))
  · exact .inl (Proofs.Shared.sortedScript_binds small
      (Nat.le_trans valid.2.1 (Nat.le_trans valid.2.2.1 (by decide))) len length eq)
  · exact .inr ⟨eq, (List.append_cancel_left same).symm⟩

theorem matches_pays {w : Wallet} (valid : w.ValidList) {own account kind : Nat}
    {signer : Signer} {m : Spec.Map} {script : List UInt8} {v : Witness}
    (h : Matches w own account signer m kind script v) :
    v.path.account = account ∧ v.path.taproot = false ∧
      PaysList w script v.path.change v.path.index := by
  obtain ⟨acc, tap, -, -, ws, rfl, -⟩ := h
  exact ⟨acc, tap, pays_list valid ws⟩

/-- The specification's destinations, with the script of the list written out. -/
theorem goes {w : Wallet} (valid : w.ValidList) {own account : Nat} {signer : Signer}
    {used : List Spec.KeyPath} {m : Spec.Map} {o : Spec.Output} {d : Spec.Destination}
    (h : DestinationOf w own account signer used m o d) : Goes w account signer used m o d := by
  rcases d with p | ⟨p, a⟩ | a | a
  · obtain ⟨v, mt, -, rfl, near⟩ := h
    obtain ⟨acc, tap, pays⟩ := matches_pays valid mt
    exact ⟨acc, tap, pays, near⟩
  · obtain ⟨v, mt, -, rfl, far, addr⟩ := h
    obtain ⟨acc, tap, pays⟩ := matches_pays valid mt
    exact ⟨acc, tap, pays, far, addr⟩
  · exact h
  · exact h

theorem funded {w : Wallet} (valid : w.ValidList) {own account : Nat} {signer : Signer}
    {bytes : List UInt8} {p : Spec.Psbt} {t : Spec.Transaction}
    {inputs : List (Spec.Output × Witness)} {ds : List Spec.Destination}
    (pay : Payment w own account signer bytes p t inputs ds) : Evidence w p t inputs := by
  refine pay.spends.imp ?_
  rintro ⟨m, input⟩ ⟨o, v⟩ ⟨⟨funding, -⟩, ⟨held, has⟩, -, -, mt⟩
  rcases funding with ⟨previous, hp, spends, -⟩ | ⟨absent, -⟩
  · exact ⟨previous, hp, spends, (matches_pays valid mt).2.2⟩
  · cases Proofs.has_unique absent has

/-- Z1 for a shared wallet: every coin is worth something. -/
theorem z1_worth {w : Wallet} {own account : Nat} {signer : Signer} {bytes p t inputs ds}
    (pay : Payment w own account signer bytes p t inputs ds) : ∀ s ∈ inputs, 0 < s.1.amount :=
  spends_worth (pay.spends.imp fun _ _ own => own.1)

/-- Z1 for a shared wallet. It always needs the previous transaction, so a file for the transaction that
BIP-322 signs needs a collision. -/
theorem z1_no_proof {w : Wallet} {own account : Nat} {signer : Signer}
    {bytes p message challenge inputs ds} (small : challenge.length < 2 ^ 64)
    (pay : Payment w own account signer bytes p
      (Spec.Message.toSign (Spec.Message.toSpend message challenge).id) inputs ds) :
    SameIdAsToSpend message challenge := by
  have rows := pay.spends
  obtain ⟨ m, maps ⟩ := List.length_eq_one_iff.mp pay.file.1.inputMaps
  simp only [maps, Spec.Message.toSign, List.zip_cons_cons, List.zip_nil_right] at rows
  obtain - | ⟨ own, - ⟩ := rows
  exact spends_to_spend small own.2.1 own.1

/-- S7. Uniqueness is of the specification's reading, so a second honest reader of the same
bytes cannot arrive at other destinations or amounts than the device shows. -/
theorem s7_shared_money : S7 inst c := by
  intro laws wallet m w bound signer named file psbt space r after decoded reviewed
  dsimp only
  obtain ⟨p, t, h, bytes⟩ := parsed decoded
  obtain ⟨inputs, ds, checked⟩ := Proofs.Shared.review_sound laws bound named h reviewed
  have pay : Payment w wallet.own.val wallet.account.val signer (Meaning.bytes file.val)
      p t inputs ds := bytes ▸ checked.payment
  refine ⟨p, t, inputs, ds, pay, checked.shows, ?_, funded bound.list.valid pay, ?_, ?_⟩
  · intro p' t' inputs' ds' other
    exact Proofs.Shared.payment_unique other pay
  · obtain ⟨fee, call, value⟩ := checked.shows.fee
    refine ⟨fee, call, ?_, pay.possible⟩
    have parts := Proofs.total_parts (outputs := t.outputs) (ds := ds) (by
      rw [← pay.goesTo.length_eq, List.length_zip, pay.file.1.outputMaps, Nat.min_self])
    have others : r.facts.to_others.val =
        Spec.totalTo Spec.Destination.isOther t.outputs ds := checked.shows.others
    have ours : r.facts.to_ourselves.val =
        Spec.totalTo Spec.Destination.isOwn t.outputs ds := checked.shows.ourselves
    have paid : fee.val = Spec.total (inputs.map (·.1)) - Spec.total t.outputs := value
    rw [others, ours]
    exact Proofs.Shared.parts_add parts pay.covered paid
  · intro i shown is_shown
    have row := of_ok (checked.shows.output i) is_shown
    change ((t.outputs.map Spec.Output.amount).zip ds)[i.val]? =
      some (shown.amount.val, Meaning.destination shown.destination) at row
    obtain ⟨amount, dest⟩ := List.getElem?_zip_eq_some.mp row
    obtain ⟨o, ho, ha⟩ : ∃ o, t.outputs[i.val]? = some o ∧ o.amount = shown.amount.val := by
      simpa [List.getElem?_map] using amount
    have lt : i.val < t.outputs.length := (List.getElem?_eq_some_iff.mp ho).1
    have hm := List.getElem?_eq_getElem (l := p.outputs) (i := i.val)
      (by rw [pay.file.1.outputMaps]; exact lt)
    obtain ⟨d, hd, reaches⟩ := Proofs.row_at pay.goesTo hm ho
    obtain rfl := Option.some.inj (hd.symm.trans dest)
    exact ⟨_, o, hm, ho, ha.symm, goes bound.list.valid reaches⟩

/-- S8, for the rows of the file. -/
theorem s8_order_of_rows : S8 inst c := by
  intro laws wallet m w bound signer named file file' psbt psbt' space space' r r' after after'
    decoded reviewed decoded' reviewed' p t p' t' encoded encoded' ins outs
  obtain ⟨q, u, h, bytes⟩ := parsed decoded
  obtain ⟨q', u', h', bytes'⟩ := parsed decoded'
  obtain ⟨rfl, rfl⟩ := Proofs.psbt_unique encoded ⟨h.valid, bytes⟩
  obtain ⟨rfl, rfl⟩ := Proofs.psbt_unique encoded' ⟨h'.valid, bytes'⟩
  obtain ⟨inputs, ds, checked⟩ := Proofs.Shared.review_sound laws bound named h reviewed
  obtain ⟨inputs', ds', checked'⟩ := Proofs.Shared.review_sound laws bound named h' reviewed'
  obtain ⟨spent, told⟩ := Proofs.Shared.reordered checked.payment checked'.payment ins outs
  have others : r.facts.to_others.val = r'.facts.to_others.val := by
    rw [checked.shows.others, checked'.shows.others]
    exact Proofs.Shared.totalTo_perm Spec.Destination.isOther told
  have ours : r.facts.to_ourselves.val = r'.facts.to_ourselves.val := by
    rw [checked.shows.ourselves, checked'.shows.ourselves]
    exact Proofs.Shared.totalTo_perm Spec.Destination.isOwn told
  obtain ⟨fee, call, value⟩ := checked.shows.fee
  obtain ⟨fee', call', value'⟩ := checked'.shows.fee
  have outputs := told.map Prod.fst
  rw [Proofs.Shared.zip_fst _ _ (Proofs.Shared.destinations_length checked.payment),
    Proofs.Shared.zip_fst _ _ (Proofs.Shared.destinations_length checked'.payment)] at outputs
  have paid : fee.val = Spec.total (inputs.map (·.1)) - Spec.total t.outputs := value
  have paid' : fee'.val = Spec.total (inputs'.map (·.1)) - Spec.total t'.outputs := value'
  have same : fee.val = fee'.val := Proofs.Shared.fee_same paid paid'
    (Proofs.Shared.total_perm (spent.map (·.1))) (Proofs.Shared.total_perm outputs)
  refine ⟨inputs, ds, inputs', ds', checked.shows, checked'.shows, spent, told,
    UScalar.eq_of_val_eq others, UScalar.eq_of_val_eq ours, ?_⟩
  rw [call, call', UScalar.eq_of_val_eq same]

/-- S8, for the list. Two devices that approved the same signers in another order, with one
threshold, show the same receiving address at every index, or both show none. The masters may
differ: each cosigner has its own. -/
theorem s8_order_of_signers (laws : Meaning.CurveLaws inst c) {wallet wallet' m m' w w'}
    (bound : Bound wallet m w) (bound' : Bound wallet' m' w')
    (perm : w.signers.Perm w'.signers) (same : w.required = w'.required) (i : U32) :
    (∀ change, witnessScript w change i.val = witnessScript w' change i.val) ∧
    ∀ address, shared_script.SharedWallet.receiving_address inst wallet c i = ok (Ok address) →
      ∃ address' text,
        shared_script.SharedWallet.receiving_address inst wallet' c i = ok (Ok address') ∧
        Meaning.Reads address text ∧ Meaning.Reads address' text := by
  refine ⟨fun change => Proofs.Shared.witnessScript_perm perm same change i.val, ?_⟩
  intro address shown
  obtain ⟨script, text, made, reads, is⟩ :=
    of_ok (s3_script_and_address inst c laws wallet m w bound i).2 shown
  obtain ⟨answer, call, result⟩ :=
    Proofs.comes_back (s3_script_and_address inst c laws wallet' m' w' bound' i).2
  rw [Proofs.Shared.witnessScript_perm perm same] at made
  rcases answer with address' | refusal
  · obtain ⟨script', text', made', reads', is'⟩ := result
    obtain rfl := Option.some.inj (made.symm.trans made')
    obtain rfl := Proofs.address_unique is is'
    exact ⟨address', text, call, reads, reads'⟩
  · rw [result] at made
    contradiction

end Theorems.Shared
