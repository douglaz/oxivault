import OxivaultSigner.Spec.File
import Mathlib.Data.List.Forall2
import OxivaultSigner.Spec.Address
import OxivaultSigner.Spec.Digest
import OxivaultSigner.Spec.Wallet

/-!
# When a file may be put before the user, and what the user is shown

The specification starts here. The files beside this one say what the standards say, and which facts a
signer must establish before it signs. They are written by hand, in plain Lean over natural numbers
and lists of bytes.
-/

namespace Spec

/-! ## Amounts -/

/-- 21,000,000 BTC in satoshis. -/
def maxMoney : Nat := 21000000 * 100000000

/-- What a list of outputs is worth. -/
def total (outputs : List Output) : Nat := (outputs.map Output.amount).sum

/-! ## Inputs -/

/-! BIP-174, Specification, per-input types. -/

/-- `PSBT_IN_NON_WITNESS_UTXO`: the previous transaction -/
def inNonWitnessUtxo : Nat := 0x00
/-- `PSBT_IN_WITNESS_UTXO`: the spent output, as the transaction format writes it -/
def inWitnessUtxo : Nat := 0x01
/-- `PSBT_IN_SIGHASH_TYPE` -/
def inSighashType : Nat := 0x03
/-- `PSBT_IN_BIP32_DERIVATION` -/
def inBip32Derivation : Nat := 0x06

/-- `previous` is the transaction that `input` spends from, and `spent` is the output it spends. -/
def Spends (input : Input) (previous : List UInt8) (spent : Output) : Prop :=
  ∃ t, EncodesEither previous t ∧ t.id = input.txid ∧ t.outputs[input.vout]? = some spent

/-- BIP-174, PSBT_IN_NON_WITNESS_UTXO and PSBT_IN_WITNESS_UTXO.
Use the transaction when present, checking any repeated output against it.
A standalone output must itself be completely and canonically encoded. -/
def SpentOutput (m : Map) (input : Input) (spent : Output) : Prop :=
  (∃ previous, m.Has inNonWitnessUtxo (some previous) ∧ Spends input previous spent ∧
    (m.Has inWitnessUtxo none ∨ m.Has inWitnessUtxo (some spent.bytes))) ∨
  (m.Has inNonWitnessUtxo none ∧ m.Has inWitnessUtxo (some spent.bytes) ∧ spent.Fits)

/-- What an input of a payment spends, for single-key and shared wallets: a coin that is worth something.
A signature for a coin of zero could be a BIP-322 proof, and a payment does not show its message. -/
def Funding (m : Map) (input : Input) (spent : Output) : Prop :=
  SpentOutput m input spent ∧ 0 < spent.amount

/-- The named field is present in every input map. -/
def AllHave (maps : List Map) (kind : Nat) : Prop :=
  ∀ m ∈ maps, ∃ value, m.Has kind (some value)

/-- Any standalone output requires every input to claim an internal key.
Ownership checks establish that exactly the Taproot inputs carry that field. -/
def Psbt.Funded (p : Psbt) : Prop :=
  AllHave p.inputs inNonWitnessUtxo ∨ AllHave p.inputs (internalKey inBip32Derivation)

/-- By its map `m`, `input` spends the output `spent`, which belongs to `key`. -/
structure SpendsOwn (w : Wallet) (m : Map) (input : Input) (spent : Output) (key : Key) :
    Prop where
  funding : Funding m input spent
  /-- BIP-174, PSBT_IN_SIGHASH_TYPE. BIP-341 DEFAULT or BIP-143 ALL. -/
  sighashType : m.Has inSighashType none ∨
    m.Has inSighashType (some (littleEndian 4 (if key.path.taproot then 0 else sighashAll)))
  owner : w.Owner m inBip32Derivation spent.script (some key)

/-! ## Outputs -/

/-- `PSBT_OUT_BIP32_DERIVATION`, a type of the outputs' maps -/
def outBip32Derivation : Nat := 0x02

/-- Which paths may be change, if the inputs spend from the keys at the paths in `used`: those on the
change branch of the one account that all inputs use, with an index at most 100 above the highest one
among the inputs and strictly below 100,000. -/
def MayBeChange (used : List KeyPath) (path : KeyPath) : Prop :=
  path.change = true ∧ (∀ input ∈ used, input.accountId = path.accountId) ∧
    path.index < 100000 ∧ ∃ input ∈ used, path.index ≤ input.index + 100

/-- What the user is told about where an output goes. -/
inductive Destination where
  /-- back to the wallet, as change -/
  | change (path : KeyPath)
  /-- to another address of the wallet: a payment to ourselves, shown with its path -/
  | own (path : KeyPath) (address : List UInt8)
  /-- to somebody else -/
  | address (address : List UInt8)
  /-- to nobody: these bytes follow `OP_RETURN` -/
  | data (bytes : List UInt8)

def Destination.isChange : Destination → Bool
  | .change _ => true
  | _ => false

def Destination.isOwn : Destination → Bool
  | .own _ _ => true
  | _ => false

def Destination.isOther : Destination → Bool
  | .address _ | .data _ => true
  | _ => false

/-- By its map `m`, `output` goes to this destination, if the inputs use the keys at the paths in
`used`. -/
def GoesTo (w : Wallet) (used : List KeyPath) (m : Map) (output : Output) : Destination → Prop
  | .change path => ∃ key, w.Owner m outBip32Derivation output.script (some key) ∧
      key.path = path ∧ MayBeChange used path
  | .own path text => ∃ key, w.Owner m outBip32Derivation output.script (some key) ∧
      key.path = path ∧ ¬ MayBeChange used path ∧ IsAddress output.script text
  | .address text => w.Owner m outBip32Derivation output.script none ∧
      IsAddress output.script text
  | .data bytes => w.Owner m outBip32Derivation output.script none ∧
      output.script = 0x6a :: bytes

/-- What the outputs are worth whose destination is of this kind. -/
def totalTo (kind : Destination → Bool) (outputs : List Output) (destinations : List Destination) :
    Nat :=
  total (((outputs.zip destinations).filter fun (_, d) => kind d).map fun (o, _) => o)

/-! ## Lock times -/

/-- BIP-68, Specification. Bit 31 of the sequence number means no delay. Without it the low 16 bits say how long,
in units of 512 seconds with bit 22 and in blocks without it. The network asks for a delay only from version 2 on,
and the signer in every version. -/
def Input.NoTimeDelay (i : Input) : Prop :=
  i.sequence.testBit 31 = true ∨ i.sequence.testBit 22 = false ∨ i.sequence % 65536 = 0

/-- BIP-68, Specification. How many confirmations the coin of this input needs. Zero denotes no delay in blocks. -/
def Input.delay (i : Input) : Nat :=
  if i.sequence.testBit 31 ∨ i.sequence.testBit 22 then 0 else i.sequence % 65536

/-- The largest number of confirmations that an input asks for. -/
def Transaction.longestDelay (t : Transaction) : Nat :=
  (t.inputs.map Input.delay).foldl max 0

/-- BIP-65, Detailed Specification (nLockTime and final sequences).
Zero denotes no delay, including when every sequence is final. -/
def Transaction.effectiveLock (t : Transaction) : Nat :=
  if t.inputs.any (fun i => i.sequence != 0xffffffff) then t.lockTime else 0

/-! ## The whole file -/

/-- `file` is the PSBT `p` for the transaction `t`. Its inputs spend the outputs and need the keys
listed in `spent`, its outputs go to the `destinations`, and everything that the signer relies on
holds. -/
structure Reviewable (file : List UInt8) (w : Wallet) (p : Psbt) (t : Transaction)
    (spent : List (Output × Key)) (destinations : List Destination) : Prop where
  /-- The bytes are this file and no other. -/
  encoded : EncodesPsbt file p t
  small : p.Small
  hasOutputs : t.outputs ≠ []
  /-- No output is spent twice. -/
  distinctInputs : (t.inputs.map fun i => (i.txid, i.vout)).Nodup
  /-- BIP-68, Specification. No input asks for a delay in time. -/
  noTimeDelay : ∀ i ∈ t.inputs, i.NoTimeDelay
  /-- BIP-65, Detailed Specification. Only heights can take effect. -/
  heightOnly : t.effectiveLock < 500000000
  funded : p.Funded
  /-- One after the other, each input with its map spends what is listed. -/
  spends : List.Forall₂ (fun (m, input) (output, key) => SpendsOwn w m input output key)
    (p.inputs.zip t.inputs) spent
  goesTo : List.Forall₂
    (fun (m, output) destination => GoesTo w (spent.map (·.2.path)) m output destination)
    (p.outputs.zip t.outputs) destinations
  /-- The amounts are possible, and the outputs are paid for. -/
  possible : total (spent.map (·.1)) ≤ maxMoney
  covered : total t.outputs ≤ total (spent.map (·.1))

end Spec
