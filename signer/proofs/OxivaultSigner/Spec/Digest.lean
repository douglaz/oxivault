import OxivaultSigner.Spec.Taproot
import OxivaultSigner.Spec.Transaction

/-!
# What a signature commits to (BIP-143 and BIP-341)

For an input that pays to a key hash (P2WPKH) and a signature of type ALL. The numbers are the ones
in BIP-143's list "Double SHA256 of the serialization of".
-/

namespace Spec

/-- "outpoint (32-byte hash + 4-byte little endian)" -/
def Input.outpoint (i : Input) : List UInt8 := i.txid ++ littleEndian 4 i.vout

/-- "If the ANYONECANPAY flag is not set, hashPrevouts is the double SHA256 of the serialization of
all input outpoints" -/
def Transaction.hashPrevouts (t : Transaction) : List UInt8 :=
  hash256 (t.inputs.flatMap Input.outpoint)

/-- "hashSequence is the double SHA256 of the serialization of nSequence of all inputs" -/
def Transaction.hashSequence (t : Transaction) : List UInt8 :=
  hash256 (t.inputs.flatMap fun i => littleEndian 4 i.sequence)

/-- "hashOutputs is the double SHA256 of the serialization of all output amount (8-byte little
endian) with scriptPubKey" -/
def Transaction.hashOutputs (t : Transaction) : List UInt8 :=
  hash256 (t.outputs.flatMap Output.bytes)

/-- "For P2WPKH witness program, the scriptCode is `0x1976a914{20-byte-pubkey-hash}88ac`." -/
def scriptCode (keyHash : List UInt8) : List UInt8 :=
  [0x19, 0x76, 0xa9, 0x14] ++ keyHash ++ [0x88, 0xac]

/-- `SIGHASH_ALL` -/
def sighashAll : Nat := 1

/-- BIP-143 ALL using the serialized script code. -/
def Transaction.digestWithCode (t : Transaction) (i : Input) (code : List UInt8) (amount : Nat) :
    List UInt8 :=
  hash256 (
    /- 1. nVersion -/ littleEndian 4 t.version ++
    /- 2. hashPrevouts -/ t.hashPrevouts ++
    /- 3. hashSequence -/ t.hashSequence ++
    /- 4. outpoint -/ i.outpoint ++
    /- 5. scriptCode of the input -/ code ++
    /- 6. value of the output spent by this input -/ littleEndian 8 amount ++
    /- 7. nSequence of the input -/ littleEndian 4 i.sequence ++
    /- 8. hashOutputs -/ t.hashOutputs ++
    /- 9. nLocktime -/ littleEndian 4 t.lockTime ++
    /- 10. sighash type -/ littleEndian 4 sighashAll)


/-- The digest for a key hash v0 witness program. -/
def Transaction.digest (t : Transaction) (i : Input) (keyHash : List UInt8) (amount : Nat) :=
  t.digestWithCode i (scriptCode keyHash) amount

/-- BIP-143's P2WSH scriptCode is the serialized witness script. In this subset every
witness script is short enough for its CompactSize length to take one byte. -/
def Transaction.witnessDigest (t : Transaction) (i : Input) (witnessScript : List UInt8) (amount : Nat) :=
  t.digestWithCode i (UInt8.ofNat witnessScript.length :: witnessScript) amount

/-! ## BIP-341, Common signature message

Only DEFAULT, key path (ext_flag = 0) and no annex. All five component
hashes use one SHA-256. The serialization of each script includes its size.
-/

/-- BIP-341, Common signature message, sha_prevouts. -/
def Transaction.shaPrevouts (t : Transaction) := sha256 (t.inputs.flatMap Input.outpoint)

/-- BIP-341, Common signature message, sha_amounts. -/
def shaAmounts (spent : List Output) := sha256 (spent.flatMap fun o => littleEndian 8 o.amount)

/-- BIP-341, Common signature message, sha_scriptpubkeys. -/
def shaScriptPubKeys (spent : List Output) := sha256 (spent.flatMap fun o => scriptBytes o.script)

/-- BIP-341, Common signature message, sha_sequences. -/
def Transaction.shaSequences (t : Transaction) :=
  sha256 (t.inputs.flatMap fun i => littleEndian 4 i.sequence)

/-- BIP-341, Common signature message, sha_outputs. -/
def Transaction.shaOutputs (t : Transaction) := sha256 (t.outputs.flatMap Output.bytes)

/-- BIP-341, Common signature message, SigMsg(0, 0). -/
def Transaction.sigMsg (t : Transaction) (spent : List Output) (index : Nat) : List UInt8 :=
  [0x00] ++                         -- hash_type
  littleEndian 4 t.version ++
  littleEndian 4 t.lockTime ++
  t.shaPrevouts ++
  shaAmounts spent ++
  shaScriptPubKeys spent ++
  t.shaSequences ++
  t.shaOutputs ++
  [0x00] ++                         -- spend_type
  littleEndian 4 index

/-- BIP-341, Taproot key path spending signature validation, epoch zero. -/
def Transaction.tapDigest (t : Transaction) (spent : List Output) (index : Nat) :=
  Taproot.taggedHash ("TapSighash".toList.map fun c => UInt8.ofNat c.toNat)
    (0x00 :: t.sigMsg spent index)

end Spec
