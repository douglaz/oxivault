import OxivaultSigner.Spec.Psbt

namespace Spec

/-! ## PSBT version 2 (BIP-370)

A transaction is distributed over the maps. Each of the fields below has a
one-byte key without key data. Other types have no effect on this calculation. -/

namespace V2

/-- Distinguish an absent field from a malformed key. -/
def field (m : Map) (kind : Nat) : Option (Option (List UInt8)) :=
  match m.fields kind with
  | [] => some none
  | [⟨_, [], v⟩] => some (some v)
  | _ => none

def required (m : Map) (kind : Nat) : Option (List UInt8) :=
  (field m kind).join

def number (width : Nat) (v : List UInt8) : Option Nat :=
  if v.length = width then some (ofLittleEndian v) else none

def optional (m : Map) (kind : Nat) (fallback : Nat) : Option Nat := do
  match ← field m kind with
  | none => some fallback
  | some v => number 4 v

/-- Counts within the signer's limits use exactly one CompactSize byte. -/
def count (m : Map) (kind limit : Nat) : Option Nat := do
  let n ← number 1 (← required m kind)
  guard (0 < n ∧ n ≤ limit)
  return n

structure Header where
  version : Nat
  fallback : Nat
  inputs : Nat
  outputs : Nat

def header (m : Map) : Option Header := do
  guard ((← field m 0x00).isNone)
  let version ← number 4 (← required m 0x02)
  let fallback ← optional m 0x03 0
  let inputs ← count m 0x04 maxInputs
  let outputs ← count m 0x05 maxOutputs
  match ← field m 0x06 with
  | none => pure ()
  | some flags =>
    let bits ← number 1 flags
    guard (bits % 4 = 0)
  return ⟨version, fallback, inputs, outputs⟩

def input (m : Map) : Option Input := do
  let txid ← required m 0x0e
  guard (txid.length = 32)
  let vout ← number 4 (← required m 0x0f)
  let sequence ← optional m 0x10 0xffffffff
  return ⟨txid, vout, [], sequence⟩

def output (m : Map) : Option Output := do
  let amount ← number 8 (← required m 0x03)
  return ⟨amount, ← required m 0x04⟩

/-- The maximum of each type, or zero if no input requires that type.
An input that specifies only one type rules out the other type. -/
structure Locks where
  height : Nat := 0
  time : Nat := 0
  heightOnly : Bool := false
  timeOnly : Bool := false

def limit (m : Map) (kind : Nat) (low high : Nat) : Option Nat := do
  match ← field m kind with
  | none => return 0
  | some bytes =>
    let n ← number 4 bytes
    guard (low ≤ n ∧ n ≤ high)
    return n

def Locks.includeInput (s : Locks) (m : Map) : Option Locks := do
  let h ← limit m 0x12 1 499999999
  let t ← limit m 0x11 500000000 0xffffffff
  return ⟨max s.height h, max s.time t,
    s.heightOnly || (h != 0 && t == 0), s.timeOnly || (t != 0 && h == 0)⟩

/-- Height wins a tie. Fallback is used only in the absence of requirements. -/
def Locks.choose (s : Locks) (fallback : Nat) : Option Nat :=
  if s.timeOnly then if s.heightOnly then none else some s.time
  else if s.height = 0 then some fallback else some s.height

end V2

end Spec
