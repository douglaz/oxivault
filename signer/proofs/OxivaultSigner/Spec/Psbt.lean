import OxivaultSigner.Spec.Transaction

/-!
# Partially signed transactions, version 0 (BIP-174)

The file format, and which files this signer can work with. The names in angle brackets are the
ones BIP-174 uses.
-/

namespace Spec

/-! ## The format -/

/-- `<keypair>`: one field of a map. -/
structure Pair where
  /-- `<keytype>` -/
  type : Nat
  /-- `<keydata>` -/
  data : List UInt8
  /-- `<valuedata>` -/
  value : List UInt8

/-- `<keytype> <keydata>`, without the length. -/
def Pair.key (p : Pair) : List UInt8 := compactSize p.type ++ p.data

/-- `<key> <value>`: `<keylen> <keytype> <keydata> <valuelen> <valuedata>`. -/
def Pair.bytes (p : Pair) : List UInt8 := scriptBytes p.key ++ scriptBytes p.value

abbrev Map := List Pair

/-- `<keypair>* 0x00` -/
def Map.bytes (m : Map) : List UInt8 := m.flatMap Pair.bytes ++ [0x00]

structure Psbt where
  global : Map
  inputs : List Map
  outputs : List Map

/-- `<magic>`: "psbt" and 0xff. -/
def magic : List UInt8 := [0x70, 0x73, 0x62, 0x74, 0xff]

/-- `<psbt> := <magic> <global-map> <input-map>* <output-map>*` -/
def Psbt.bytes (p : Psbt) : List UInt8 :=
  magic ++ p.global.bytes ++ p.inputs.flatMap Map.bytes ++ p.outputs.flatMap Map.bytes

/-! Every number must fit the space that the format gives it, and no map has two fields with the
same key. -/

def Pair.Fits (p : Pair) : Prop :=
  p.type < 2 ^ 64 ∧ p.key.length < 2 ^ 64 ∧ p.value.length < 2 ^ 64

def Map.Fits (m : Map) : Prop :=
  (∀ p ∈ m, p.Fits) ∧ (m.map Pair.key).Nodup

/-! ## Looking up fields -/

/-- All fields of one type, whatever their key data. -/
def Map.fields (m : Map) (type : Nat) : List Pair := m.filter (·.type == type)

/-- For a type that is defined without key data: the map has exactly this value for it, or for
`none` no such field. -/
def Map.Has (m : Map) (type : Nat) : Option (List UInt8) → Prop
  | none => m.fields type = []
  | some value => m.fields type = [{ type, data := [], value }]

/-! Types of the global map. -/

/-- `PSBT_GLOBAL_UNSIGNED_TX` -/
def globalUnsignedTx : Nat := 0x00
/-- `PSBT_GLOBAL_VERSION` -/
def globalVersion : Nat := 0xfb

/-! ## Files that this signer can work with -/

def maxInputs : Nat := 64
def maxOutputs : Nat := 64

/-- A transaction that this signer can be asked to sign: no input has a script yet, and the limits
hold. -/
def Transaction.Unsigned (t : Transaction) : Prop :=
  (∀ i ∈ t.inputs, i.script = []) ∧
  t.inputs.length ≤ maxInputs ∧ t.outputs.length ≤ maxOutputs

/-- BIP-370 excludes the new transaction fields from version 0, regardless of key data. -/
def Map.Excludes (m : Map) (first last : Nat) : Prop :=
  ∀ field ∈ m, ¬ (first ≤ field.type ∧ field.type ≤ last)

/-- `p` is a PSBT of version 0 for the unsigned transaction `t`. Fields that this specification does
not name may be there, with any content. -/
structure Psbt.For (p : Psbt) (t : Transaction) : Prop where
  global : p.global.Fits
  inputs : ∀ m ∈ p.inputs, m.Fits
  outputs : ∀ m ∈ p.outputs, m.Fits
  /-- "If omitted, the version number is 0." -/
  version : p.global.Has globalVersion none ∨ p.global.Has globalVersion (some (littleEndian 4 0))
  /-- The transaction to sign, without scripts and without witness data. -/
  transaction : p.global.Has globalUnsignedTx (some t.bytes)
  fits : t.Fits
  unsigned : t.Unsigned
  /-- One map for each input and one for each output, in the same order. -/
  inputMaps : p.inputs.length = t.inputs.length
  outputMaps : p.outputs.length = t.outputs.length
  globalTypes : p.global.Excludes 0x02 0x06
  inputTypes : ∀ m ∈ p.inputs, m.Excludes 0x0e 0x12
  outputTypes : ∀ m ∈ p.outputs, m.Excludes 0x03 0x04

def maxFields : Nat := 40

/-- The signer's own limit, which the format does not have. Every key is compared with all others of its map,
and that must not take long. -/
structure Psbt.Small (p : Psbt) : Prop where
  global : p.global.length ≤ maxFields
  inputs : ∀ m ∈ p.inputs, m.length ≤ maxFields
  outputs : ∀ m ∈ p.outputs, m.length ≤ maxFields

/-- `bytes` are exactly the file `p`, for the transaction `t`. -/
def EncodesPsbt (bytes : List UInt8) (p : Psbt) (t : Transaction) : Prop :=
  p.For t ∧ p.bytes = bytes

end Spec
