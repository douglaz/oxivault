import OxivaultSigner.Spec.Ripemd160

/-!
# Transactions

How a transaction is written as bytes, with witness data and without, and what its ID is.
Sources: the Bitcoin protocol documentation for the original format, BIP-144 for witness data,
BIP-141 for the ID.
-/

namespace Spec

/-- Bitcoin's variable-length number, in its shortest form. -/
def compactSize (n : Nat) : List UInt8 :=
  if n < 0xfd then littleEndian 1 n
  else if n < 2 ^ 16 then 0xfd :: littleEndian 2 n
  else if n < 2 ^ 32 then 0xfe :: littleEndian 4 n
  else 0xff :: littleEndian 8 n

/-! ## Transactions -/

structure Input where
  /-- ID of the previous transaction, in the byte order of the transaction format. -/
  txid : List UInt8
  /-- Position of the spent output in that transaction. -/
  vout : Nat
  script : List UInt8
  sequence : Nat

structure Output where
  /-- In satoshis. -/
  amount : Nat
  script : List UInt8

structure Transaction where
  version : Nat
  inputs : List Input
  outputs : List Output
  lockTime : Nat

/-- A script is written after its length. -/
def scriptBytes (script : List UInt8) : List UInt8 :=
  compactSize script.length ++ script

def Input.bytes (i : Input) : List UInt8 :=
  i.txid ++ littleEndian 4 i.vout ++ scriptBytes i.script ++ littleEndian 4 i.sequence

def Output.bytes (o : Output) : List UInt8 :=
  littleEndian 8 o.amount ++ scriptBytes o.script

/-- The transaction format without witness data. -/
def Transaction.bytes (t : Transaction) : List UInt8 :=
  littleEndian 4 t.version ++
  compactSize t.inputs.length ++ t.inputs.flatMap Input.bytes ++
  compactSize t.outputs.length ++ t.outputs.flatMap Output.bytes ++
  littleEndian 4 t.lockTime

/-! Every number must fit the space that the format gives it. -/

def Input.Fits (i : Input) : Prop :=
  i.txid.length = 32 ∧ i.vout < 2 ^ 32 ∧ i.script.length < 2 ^ 64 ∧ i.sequence < 2 ^ 32

def Output.Fits (o : Output) : Prop :=
  o.amount < 2 ^ 64 ∧ o.script.length < 2 ^ 64

/-- A transaction that the format can express. One without inputs is left out, because its bytes
could also be read as the witness format. -/
def Transaction.Fits (t : Transaction) : Prop :=
  t.version < 2 ^ 32 ∧ t.lockTime < 2 ^ 32 ∧
  t.inputs ≠ [] ∧ t.inputs.length < 2 ^ 64 ∧ t.outputs.length < 2 ^ 64 ∧
  (∀ i ∈ t.inputs, i.Fits) ∧ (∀ o ∈ t.outputs, o.Fits)

/-- `bytes` are exactly the transaction `t`, with nothing missing and nothing left over. -/
def Encodes (bytes : List UInt8) (t : Transaction) : Prop :=
  t.Fits ∧ t.bytes = bytes

/-! ## Witness data (BIP-144) -/

/-- The witness data of one input: a stack of items. -/
abbrev Witness := List (List UInt8)

/-- "txinwitness": the number of items, then each item after its length. -/
def Witness.bytes (w : Witness) : List UInt8 :=
  compactSize w.length ++ w.flatMap scriptBytes

/-- The transaction format with witness data:
`[nVersion][marker][flag][txins][txouts][witness][nLockTime]`, with marker 0 and flag 1. -/
def Transaction.bytesWithWitness (t : Transaction) (witnesses : List Witness) : List UInt8 :=
  littleEndian 4 t.version ++ [0x00, 0x01] ++
  compactSize t.inputs.length ++ t.inputs.flatMap Input.bytes ++
  compactSize t.outputs.length ++ t.outputs.flatMap Output.bytes ++
  witnesses.flatMap Witness.bytes ++
  littleEndian 4 t.lockTime

def Witness.Fits (w : Witness) : Prop :=
  w.length < 2 ^ 64 ∧ ∀ item ∈ w, item.length < 2 ^ 64

/-- `bytes` are exactly the transaction `t` with this witness data: one stack for each input. If all
stacks are empty, BIP-144 requires the format without witness data. -/
def EncodesWithWitness (bytes : List UInt8) (t : Transaction) (witnesses : List Witness) : Prop :=
  t.Fits ∧ witnesses.length = t.inputs.length ∧ (∀ w ∈ witnesses, w.Fits) ∧
  (∃ w ∈ witnesses, w ≠ []) ∧ t.bytesWithWitness witnesses = bytes

/-- `bytes` are exactly the transaction `t`, with witness data or without. -/
def EncodesEither (bytes : List UInt8) (t : Transaction) : Prop :=
  Encodes bytes t ∨ ∃ witnesses, EncodesWithWitness bytes t witnesses

/-- The transaction ID (BIP-141, "txid"): the double SHA-256 of the format without witness data, in
the byte order of the transaction format. Explorers and wallets show it in reverse. -/
def Transaction.id (t : Transaction) : List UInt8 := hash256 t.bytes

end Spec
