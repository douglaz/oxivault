import OxivaultSigner.Spec.Digest
import OxivaultSigner.Spec.Wallet

/-! # BIP-322 simple, one key and SIGHASH_ALL -/

namespace Spec.Message

def commitment (message : List UInt8) :=
  Taproot.taggedHash ("BIP0322-signed-message".toList.map fun c => UInt8.ofNat c.toNat) message

/-- The null outpoint, OP_0 PUSH32 and the message commitment. -/
def toSpend (message challenge : List UInt8) : Transaction :=
  ⟨0, [⟨List.replicate 32 0, 0xffffffff, [0, 32] ++ commitment message, 0⟩],
    [⟨0, challenge⟩], 0⟩

def input (id : List UInt8) : Input := ⟨id, 0, [], 0⟩

def toSign (id : List UInt8) : Transaction :=
  ⟨0, [input id], [⟨0, [0x6a]⟩], 0⟩

/-- BIP-341 SigMsg(ALL, 0), no annex. The only spent output has value zero. -/
def tapAll (t : Transaction) (challenge : List UInt8) :=
  Taproot.taggedHash ("TapSighash".toList.map fun c => UInt8.ofNat c.toNat)
    ([0, 1] ++ littleEndian 4 t.version ++ littleEndian 4 t.lockTime ++
     t.shaPrevouts ++ shaAmounts [⟨0, challenge⟩] ++ shaScriptPubKeys [⟨0, challenge⟩] ++
     t.shaSequences ++ t.shaOutputs ++ [0] ++ littleEndian 4 0)

def digest (message : List UInt8) (key : Key) :=
  let id := (toSpend message key.script).id
  if key.path.taproot then tapAll (toSign id) key.script
  else (toSign id).digest (input id) (hash160 key.publicKey) 0

/-- Any different transaction funding this outpoint would have to share the
double SHA-256 of the null-input serialization. No hash property is assumed here. -/
theorem funding (message challenge : List UInt8) (funding : Transaction)
    (same : funding.id = (toSpend message challenge).id)
    (different : funding.bytes ≠ (toSpend message challenge).bytes) :
    ∃ virtual : Transaction, virtual.version = 0 ∧
      virtual.inputs = [⟨List.replicate 32 0, 0xffffffff, [0, 32] ++ commitment message, 0⟩] ∧
      virtual.outputs = [⟨0, challenge⟩] ∧ virtual.lockTime = 0 ∧
      (toSign virtual.id).inputs = [⟨hash256 virtual.bytes, 0, [], 0⟩] ∧
      funding.bytes ≠ virtual.bytes ∧ hash256 funding.bytes = hash256 virtual.bytes :=
  ⟨toSpend message challenge, rfl, rfl, rfl, rfl, rfl, different, same⟩

end Spec.Message
