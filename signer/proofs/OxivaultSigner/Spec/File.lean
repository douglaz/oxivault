import Mathlib.Data.List.Forall2
import OxivaultSigner.Spec.V2

/-! # When a file encodes a transaction -/

namespace Spec

structure Psbt.Version0 (p : Psbt) (t : Transaction) : Prop where
  /-- "If omitted, the version number is 0." -/
  version : p.global.Has globalVersion none ∨ p.global.Has globalVersion (some (littleEndian 4 0))
  /-- The transaction to sign, without scripts and without witness data. -/
  transaction : p.global.Has globalUnsignedTx (some t.bytes)
  globalTypes : p.global.Excludes 0x02 0x06
  inputTypes : ∀ m ∈ p.inputs, m.Excludes 0x0e 0x12
  outputTypes : ∀ m ∈ p.outputs, m.Excludes 0x03 0x04

/-- All maps refer to the transaction at the corresponding position.
The version 2 header excludes mutable transactions at this signer.
A fixed file can keep its flags when signed with ALL or DEFAULT. -/
def Psbt.Version2 (p : Psbt) (t : Transaction) : Prop :=
  p.global.Has globalVersion (some (littleEndian 4 2)) ∧
  ∃ (g : V2.Header) (locks : V2.Locks), V2.header p.global = some g ∧
    g.version = t.version ∧ g.inputs = t.inputs.length ∧ g.outputs = t.outputs.length ∧
    List.Forall₂ (fun m i => V2.input m = some i) p.inputs t.inputs ∧
    List.Forall₂ (fun m o => V2.output m = some o) p.outputs t.outputs ∧
    p.inputs.foldlM V2.Locks.includeInput {} = some locks ∧
    locks.choose g.fallback = some t.lockTime

structure Psbt.For (p : Psbt) (t : Transaction) : Prop where
  global : p.global.Fits
  inputs : ∀ m ∈ p.inputs, m.Fits
  outputs : ∀ m ∈ p.outputs, m.Fits
  fits : t.Fits
  unsigned : t.Unsigned
  /-- One map for each input and one for each output, in the same order. -/
  inputMaps : p.inputs.length = t.inputs.length
  outputMaps : p.outputs.length = t.outputs.length
  format : p.Version0 t ∨ p.Version2 t

/-- `bytes` are exactly the file `p`, for the transaction `t`. -/
def EncodesPsbt (bytes : List UInt8) (p : Psbt) (t : Transaction) : Prop :=
  p.For t ∧ p.bytes = bytes

end Spec
