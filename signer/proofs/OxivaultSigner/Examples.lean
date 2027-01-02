import OxivaultSigner.Theorems

/-!
# Examples

The theorems speak about something: here are files that are accepted, one of them with change, and
one that is refused for each reason. `Run.lean` has a run from seed words' seed to a signed file.

The accepted ones are proven. The refused ones are `#guard`s: Lean runs the translated Rust and
compares the reason. That is a test, not a proof, and no theorem rests on it.
-/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal)
open core_rs.psbt (Psbt)
open core_rs.derive (KeyPath)
open core_rs.keys (Wallet WalletKey)
open core_rs.signed (Signature)
open core_rs.review (Review SigningRequest Shown Destination)
open core.result.Result (Ok Err)

namespace Examples

/-! ## Making Rust values -/

def slice {α : Type} (l : List α) (small : l.length < 2 ^ 32 := by decide) : Slice α :=
  .from l (by scalar_tac)

def u8s (l : List UInt8) : List U8 := l.map fun b => ⟨ b.toBitVec ⟩

theorem meaning_u8s (l : List UInt8) : Meaning.bytes (u8s l) = l := by
  simp [Meaning.bytes, u8s, Meaning.byte, Function.comp_def]

/-! ## The wallet

It has keys 1 and 2 for receiving, and 14 for change. These are not real keys: a review only hashes
them. The last section has a run with real ones. -/

def path (n : Nat) : Spec.KeyPath := { account := 0, change := 10 ≤ n, index := n }
def publicKey (n : Nat) : List UInt8 := List.replicate 33 (UInt8.ofNat n)
def fingerprint : List UInt8 := [0xd3, 0x4d, 0xb3, 0x3f]

def walletKey (n : U32) : WalletKey where
  path := { account := 0#u32, taproot := false, change := 10 ≤ n.val, index := n }
  tap_script := Array.repeat 34#usize 0#u8
  public_key := Array.make 33#usize (u8s (publicKey n.val)) (by simp [u8s, publicKey])

def wallet : Wallet where
  -- A review does not ask for the master key.
  master := { key := { secret := Array.repeat 32#usize 0#u8, chain_code := Array.repeat 32#usize 0#u8 },
              fingerprint := Array.repeat 4#usize 0#u8 }
  fingerprint := Array.make 4#usize (u8s fingerprint) (by simp [u8s, fingerprint])
  keys := slice [walletKey 1#u32, walletKey 2#u32, walletKey 14#u32]

def key (n : Nat) : Spec.Key := { path := path n, publicKey := publicKey n, script := Spec.p2wpkh (publicKey n) }

theorem wallet_means : Meaning.wallet wallet =
    { fingerprint := fingerprint, HasKey := (· ∈ [key 1, key 2, key 14]) } := by
  simp [Meaning.wallet, wallet, meaning_u8s, slice, Meaning.key, walletKey, key, Meaning.path, path, Spec.originKey]

def own (n : Nat) : List UInt8 := Spec.p2wpkh (publicKey n)

/-- The field that says that something belongs to key `n`. -/
def claim (type n : Nat) : Spec.Pair := ⟨ type, publicKey n, Spec.derivation fingerprint (path n) ⟩

/-! ## Two coins of 60,000 and 50,000 satoshis pay 70,000 to a shop and 39,000 back -/

def shop : List UInt8 := Spec.witnessScript 0 (List.replicate 20 0xbb)

def coin (id : List UInt8) (vout : Nat) : Spec.Input :=
  { txid := id, vout := vout, script := [], sequence := 0xfffffffd }

def pays (inputs : List Spec.Input) (outputs : List Spec.Output) : Spec.Transaction :=
  { version := 2, inputs := inputs, outputs := outputs, lockTime := 800000 }

def first : Spec.Transaction :=
  pays [{ coin (List.replicate 32 9) 7 with script := [1, 2, 3] }] [⟨ 5, shop ⟩, ⟨ 60000, own 1 ⟩]
def second : Spec.Transaction := pays [coin (List.replicate 32 8) 0] [⟨ 50000, own 2 ⟩]
def payment : Spec.Transaction :=
  pays [coin first.id 1, coin second.id 0] [⟨ 70000, shop ⟩, ⟨ 39000, own 14 ⟩]

def previous (t : Spec.Transaction) : Spec.Pair := ⟨ Spec.inNonWitnessUtxo, [], t.bytes ⟩

/-- The file, with a field in the global map that the signer does not know. The map of the output
that goes back is `back`. -/
def file (back : Spec.Map) : Spec.Psbt where
  global := [⟨ Spec.globalUnsignedTx, [], payment.bytes ⟩, ⟨ Spec.globalVersion, [], [0, 0, 0, 0] ⟩,
    ⟨ 0x77, [1, 2], [3] ⟩]
  inputs := [[previous first, claim Spec.inBip32Derivation 1],
    [previous second, claim Spec.inBip32Derivation 2]]
  outputs := [[], back]

/-- `lengths` proves that something short is short. -/
macro "lengths" : tactic => `(tactic| simp [Spec.Transaction.Fits, Spec.Input.Fits, Spec.Output.Fits,
  Spec.Transaction.bytes, Spec.Input.bytes, Spec.Output.bytes, Spec.scriptBytes, Spec.compactSize,
  Spec.Transaction.id, Spec.Pair.Fits, Spec.Pair.key, Spec.derivation, Spec.KeyPath.numbers,
  first, second, payment, pays, coin, shop, own, Spec.p2wpkh, Spec.witnessScript, publicKey,
  previous, claim, fingerprint, Spec.inNonWitnessUtxo, Spec.inBip32Derivation,
  Spec.outBip32Derivation, Spec.globalUnsignedTx, Spec.globalVersion])

theorem file_for_payment (back : Spec.Map) (fits : back.Fits) :
    (file back).For payment ↔ back.Excludes 3 4 := by
  constructor
  · intro h
    rcases h.format with zero | two
    · exact zero.outputTypes back (by simp [file])
    · have bad := Proofs.has_unique (show (file back).global.Has Spec.globalVersion
          (some (Spec.littleEndian 4 0)) from rfl) two.1
      exact False.elim ((by decide : some (Spec.littleEndian 4 0) ≠ some (Spec.littleEndian 4 2)) bad)
  intro allowed
  refine ⟨ ⟨ ?_, ?_ ⟩, ?_, ?_, by lengths, ?_, rfl, rfl, .inl ⟨.inr rfl, rfl, ?_, ?_, ?_⟩ ⟩
  · simp only [file, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨ ?_, ?_, ?_ ⟩ <;> lengths
  · simp only [file, List.map_cons, List.map_nil, Spec.Pair.key]; decide
  · simp only [file, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Spec.Map.Fits, List.map_cons, List.map_nil]
    refine ⟨ ⟨ ⟨ ?_, ?_ ⟩, ?_ ⟩, ⟨ ⟨ ?_, ?_ ⟩, ?_ ⟩ ⟩ <;> first | decide | lengths
  · simp only [file, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ by simp [Spec.Map.Fits], fits ⟩
  · simp [Spec.Transaction.Unsigned, payment, pays, coin, Spec.maxInputs, Spec.maxOutputs]

  · simp [file, Spec.Map.Excludes, Spec.globalUnsignedTx, Spec.globalVersion]
  · simp [file, Spec.Map.Excludes, previous, claim, Spec.inNonWitnessUtxo, Spec.inBip32Derivation]
  · simpa [file, Spec.Map.Excludes] using allowed

/-- Key `n` owns its script, if the map claims it. -/
theorem owns (m : Spec.Map) (type n : Nat) (mem : key n ∈ [key 1, key 2, key 14]) (small : n < 100)
    (one : ({ fingerprint, HasKey := (· ∈ [key 1, key 2, key 14]) } : Spec.Wallet).claims m type =
      [⟨false, publicKey n, Spec.derivation fingerprint (path n)⟩])
    (fields : m.KeyOnly type) (internal : m.Internal type false (publicKey n)) :
    (Meaning.wallet wallet).Owner m type (own n) (some (key n)) := by
  rw [wallet_means]
  exact ⟨ mem, by simp [Spec.KeyPath.Valid, key, path]; omega, one, rfl, fields, internal ⟩

theorem spends (t : Spec.Transaction) (n vout amount : Nat) (fits : t.Fits)
    (output : t.outputs[vout]? = some ⟨ amount, own n ⟩) (worth : 0 < amount) (mem : key n ∈ [key 1, key 2, key 14])
    (small : n < 100) : Spec.SpendsOwn (Meaning.wallet wallet)
      [previous t, claim Spec.inBip32Derivation n] (coin t.id vout) ⟨ amount, own n ⟩ (key n) where
  funding := ⟨ .inl ⟨ t.bytes, rfl, ⟨ t, .inl ⟨ fits, rfl ⟩, rfl, output ⟩, .inl rfl ⟩, worth ⟩
  sighashType := .inl rfl
  owner := owns _ _ n mem small rfl (by simp [Spec.Map.KeyOnly, Spec.Pair.KeyOnly,
    Spec.tapDerivation, previous, claim, Spec.inBip32Derivation, Spec.inNonWitnessUtxo]) rfl

theorem reviewable (bytes : List UInt8) (back : Spec.Map) (fits : back.Fits)
    (small : back.length ≤ Spec.maxFields) (h : bytes = (file back).bytes) (d : Spec.Destination)
    (goes : Spec.GoesTo (Meaning.wallet wallet) [path 1, path 2] back ⟨ 39000, own 14 ⟩ d) :
    Spec.Reviewable bytes (Meaning.wallet wallet) (file back) payment
      [(⟨ 60000, own 1 ⟩, key 1), (⟨ 50000, own 2 ⟩, key 2)]
      [.address (Spec.segwitAddress 0 (List.replicate 20 0xbb)), d] ↔ back.Excludes 3 4 := by
  constructor
  · exact fun r => (file_for_payment back fits).mp r.encoded.1
  intro allowed
  exact {
    encoded := ⟨ (file_for_payment back fits).mpr allowed, h.symm ⟩
    small := ⟨ by simp [file, Spec.maxFields], by simp [file, Spec.maxFields], by simpa [file] using small ⟩
    hasOutputs := by simp [payment, pays]
    distinctInputs := by simp [payment, pays, coin]
    noTimeDelay := by simp only [payment, pays, coin, Spec.Input.NoTimeDelay, List.forall_mem_cons]; decide
    heightOnly := by decide
    funded := by
      left
      intro m hm
      simp only [file, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact ⟨first.bytes, rfl⟩
      · exact ⟨second.bytes, rfl⟩
    spends := .cons (spends first 1 1 60000 (by lengths) rfl (by decide) (by simp) (by decide))
      (.cons (spends second 2 0 50000 (by lengths) rfl (by decide) (by simp) (by decide)) .nil)
    goesTo := .cons ⟨ ⟨rfl, by simp [Spec.Map.KeyOnly]⟩, .inr (.inr ⟨ 0, _, by simp [Spec.ValidProgram], rfl,
      rfl ⟩) ⟩ (.cons goes .nil)
    possible := by simp [Spec.total, Spec.maxMoney]
    covered := by simp [Spec.total, payment, pays] }

/-- Key 14 is near enough to the keys 1 and 2 of the inputs. -/
theorem near : Spec.MayBeChange [path 1, path 2] (path 14) :=
  ⟨ rfl, by simp [path, Spec.KeyPath.accountId], by decide, path 2, by simp, by simp [path] ⟩

/-- With a claim for the output that goes back, the file may be reviewed, and that output is change. -/
theorem with_change : Spec.Reviewable (file [claim Spec.outBip32Derivation 14]).bytes
    (Meaning.wallet wallet) (file [claim Spec.outBip32Derivation 14]) payment
    [(⟨ 60000, own 1 ⟩, key 1), (⟨ 50000, own 2 ⟩, key 2)]
    [.address (Spec.segwitAddress 0 (List.replicate 20 0xbb)), .change (path 14)] :=
  (reviewable _ [claim Spec.outBip32Derivation 14] ⟨ by simp only [List.mem_singleton, forall_eq]; lengths, by simp ⟩ (by simp [Spec.maxFields]) rfl (.change (path 14))
    ⟨ key 14, owns _ _ 14 (by simp) (by decide) rfl (by simp [Spec.Map.KeyOnly,
      Spec.Pair.KeyOnly, Spec.tapDerivation, claim, Spec.outBip32Derivation]) rfl, rfl, near ⟩).mpr (by simp [Spec.Map.Excludes, claim, Spec.outBip32Derivation])

/-- Without the claim too, and the output is an address like any other. -/
theorem without_change : Spec.Reviewable (file []).bytes (Meaning.wallet wallet) (file []) payment
    [(⟨ 60000, own 1 ⟩, key 1), (⟨ 50000, own 2 ⟩, key 2)]
    [.address (Spec.segwitAddress 0 (List.replicate 20 0xbb)),
      .address (Spec.segwitAddress 0 (Spec.hash160 (publicKey 14)))] :=
  (reviewable _ [] (by simp [Spec.Map.Fits]) (by simp) rfl
    (.address (Spec.segwitAddress 0 (Spec.hash160 (publicKey 14))))
    ⟨ ⟨rfl, by simp [Spec.Map.KeyOnly]⟩, .inr (.inr ⟨ 0, _, by simp [Spec.ValidProgram], by
      simp [own, Spec.p2wpkh, Spec.witnessScript], rfl ⟩) ⟩).mpr (by simp [Spec.Map.Excludes])

/-! ## One refusal for each reason -/

deriving instance DecidableEq for core_rs.refusal.Refusal

/-- `call` comes back with this refusal. -/
def refuses {α : Type} (call : Result (core.result.Result α refusal.Refusal))
    (reason : refusal.Refusal) : Bool :=
  match call.match with
  | .ok (Err e) => e == reason
  | _ => false

def bytesOf (l : List UInt8) : Slice U8 :=
  if h : l.length < 2 ^ 32 then slice (u8s l) (by simpa [u8s] using h) else slice []

def parse (l : List UInt8) := Psbt.parse (bytesOf l)

/-- Goes on after a call that came back with a value. -/
def next {α β : Type} (call : Result (core.result.Result α refusal.Refusal))
    (f : α → Result (core.result.Result β refusal.Refusal)) :
    Result (core.result.Result β refusal.Refusal) := do
  let r ← call
  match r with
  | Ok value => f value
  | Err e => ok (Err e)

/-- The file above, with change. -/
def usual : Spec.Psbt := file [claim Spec.outBip32Derivation 14]

/-- The review of a file, once the keys are derived. -/
def review (p : Spec.Psbt) := next (parse p.bytes) fun file => Review.check file wallet

/-- A file for another transaction, with empty maps. -/
def fileFor (t : Spec.Transaction) (inputs : List Spec.Map := t.inputs.map fun _ => [])
    (outputs : List Spec.Map := t.outputs.map fun _ => []) : Spec.Psbt :=
  { global := [⟨ Spec.globalUnsignedTx, [], t.bytes ⟩], inputs, outputs }

def coins (n : Nat) : List Spec.Input := (List.range n).map (coin first.id)

/-- The transaction with these outputs instead. -/
def pay (outputs : List Spec.Output) : Spec.Psbt := fileFor (pays payment.inputs outputs) usual.inputs

/-- The file with one more field in the global map, in the map of the first input or in the map of
the change. -/
def withGlobal (p : Spec.Pair) : Spec.Psbt := { usual with global := usual.global ++ [p] }
def withInput (p : Spec.Pair) : Spec.Psbt :=
  { usual with inputs := [[previous first, claim Spec.inBip32Derivation 1, p], usual.inputs[1]!] }
def withClaims (m : Spec.Map) : Spec.Psbt := { usual with outputs := [[], m] }

#guard !refuses (review usual) .Truncated && (review usual).match matches .ok (Ok _)
#guard refuses (parse (usual.bytes.take 50)) .Truncated
#guard refuses (parse (usual.bytes ++ [0])) .TrailingBytes
#guard refuses (parse (Spec.magic ++ [0xfd, 2, 0])) .NonMinimalCompactSize
#guard refuses (parse (fileFor (pays [] payment.outputs)).bytes) .NoInputs
#guard refuses (parse (fileFor (pays (coins 65) payment.outputs)).bytes) .TooManyInputs
#guard refuses (parse (fileFor (pays (coins 1) (List.replicate 65 ⟨ 1, shop ⟩))).bytes) .TooManyOutputs
#guard refuses (parse (fileFor first).bytes) .InputScriptNotEmpty
#guard refuses (parse (usual.bytes.set 4 0xfe)) .NotAPsbt
#guard refuses (parse (withGlobal ⟨ 0x77, [1, 2], [] ⟩).bytes) .DuplicateKey
#guard refuses (parse { usual with global := (List.range 41).map (⟨ ·, [], [] ⟩) }.bytes) .TooManyFields
#guard refuses (parse (withGlobal ⟨ 0x00, [1], [] ⟩).bytes) .UnexpectedKeyData
#guard refuses (parse { usual with global := [] }.bytes) .NoUnsignedTransaction
#guard refuses (parse { fileFor payment with
  global := [⟨ 0x00, [], payment.bytes ⟩, ⟨ 0xfb, [], [2, 0, 0, 0] ⟩] }.bytes) .MixedVersions
#guard refuses (parse { fileFor payment with
  global := [⟨ 0x00, [], payment.bytes ⟩, ⟨ 0xfb, [], [1, 0, 0, 0] ⟩] }.bytes) .UnknownPsbtVersion
#guard refuses (next (parse usual.bytes) fun file =>
  core_rs.unsigned.UnsignedTransaction.input file.transaction 2#usize) .OutOfRange

#guard refuses (review (pay [])) .NoOutputs
#guard refuses (review (fileFor (pays [coin first.id 1, coin first.id 1] payment.outputs)))
  .DuplicateInput
#guard refuses (review { usual with inputs := [[], []] }) .NoPreviousTransaction
#guard refuses (review { usual with inputs := [usual.inputs[0]!, usual.inputs[0]!] }) .PreviousTransactionMismatch
#guard refuses (review (fileFor (pays [coin first.id 2, coin second.id 0] payment.outputs)
  usual.inputs)) .PreviousOutputMissing
#guard refuses (review { usual with inputs :=
  [[⟨ 0x00, [], first.bytesWithWitness [[]] ⟩], usual.inputs[1]!] }) .EmptyWitness
#guard refuses (review (withInput ⟨ 0x01, [], (⟨ 59999, own 1 ⟩ : Spec.Output).bytes ⟩))
  .WitnessUtxoMismatch
-- A proof of BIP-322 that asks to be signed as a payment.
#guard
  let virtual := Spec.Message.toSpend [0x68, 0x69] (own 1)
  refuses (review (fileFor (Spec.Message.toSign virtual.id)
    [[previous virtual, claim Spec.inBip32Derivation 1]])) .WorthlessCoin
#guard refuses (review (withInput ⟨ 0x03, [], [0x81, 0, 0, 0] ⟩)) .UnexpectedSighashType
#guard refuses (review { usual with inputs := [[previous first], usual.inputs[1]!] }) .InputNotOurs
#guard refuses (review (withClaims [claim 2 14, claim 2 1])) .TwoClaims
#guard refuses (review (withClaims [⟨ 2, publicKey 14, Spec.derivation fingerprint
  { account := 0, change := true, index := 2 ^ 31 } ⟩])) .UnexpectedPath
#guard refuses (review (withClaims [claim 2 15])) .KeyMismatch
#guard refuses (review (withClaims [claim 2 1])) .ScriptMismatch
#guard refuses (review (pay [⟨ Spec.maxMoney + 1, shop ⟩])) .AmountTooLarge
#guard refuses (review (pay [⟨ 110001, shop ⟩])) .OutputsExceedInputs
-- Scripts without an address: none at all, version 0 with 21 bytes, and a bare public key.
#guard [[], [0x00, 21] ++ List.replicate 21 7, [0x21] ++ List.replicate 33 2 ++ [0xac]].all
  fun script => refuses (review (pay [⟨ 1, script ⟩])) .NoAddress
#guard refuses (next (review usual) fun r => Review.decide r .Reject) .Rejected

/-! The file above gets two signatures. These are not real ones: the last step of signing, which has
the signatures already, only copies them. -/

def signature (byte length : Nat) : Signature where
  encoded := Array.make 72#usize (List.replicate 72 ⟨ BitVec.ofNat 8 byte ⟩) (by simp)
  length := if h : length < 2 ^ 32 then .ofNatCore length (by scalar_tac) else 0#usize

/-- Reviews and approves the file, writes it with the signatures into memory of this size, and gives
the bytes. -/
def write (p : Spec.Psbt) (signatures : List Signature) (size : Nat) :=
  next (review p) fun r => next (Review.decide r .Approve) fun request => do
    let list := if h : signatures.length < 2 ^ 32 then slice signatures h else slice []
    let (answer, after) ←
      core_rs.signed.write request.file request.wallet list (bytesOf (List.replicate size 0xee))
    next (ok answer) fun length => ok (Ok ((Meaning.bytes after.val).take length.val))

def two : List Signature := [signature 0x30 71, signature 0x31 8]
def signed : Spec.Psbt := usual.sign [key 1, key 2]
  [List.replicate 71 0x30, List.replicate 8 0x31]

#guard (write usual two signed.bytes.length).match matches .ok (Ok _)
#guard match (write usual two 2000).match with
  | .ok (Ok bytes) => bytes == signed.bytes
  | _ => false
#guard refuses (write usual two (signed.bytes.length - 1)) .OutputTooSmall
#guard refuses (write usual [signature 0x30 71] 2000) .SignatureCount
#guard refuses (write usual [signature 0x30 71, signature 0x31 73] 2000) .SignatureLength
#guard refuses (write usual [signature 0x30 7, signature 0x31 8] 2000) .SignatureLength
#guard refuses (write (withInput (Spec.partialSig (publicKey 1) [0x30])) two 2000) .AlreadySigned

end Examples
