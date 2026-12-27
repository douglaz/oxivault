import OxivaultSigner.Spec.Transaction

/-!
# What a signature commits to (BIP-143)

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

/-- The digest for input `i` of `t`, which spends `amount` satoshis from the key with this hash. -/
def Transaction.digest (t : Transaction) (i : Input) (keyHash : List UInt8) (amount : Nat) :
    List UInt8 :=
  hash256 (
    /- 1. nVersion -/ littleEndian 4 t.version ++
    /- 2. hashPrevouts -/ t.hashPrevouts ++
    /- 3. hashSequence -/ t.hashSequence ++
    /- 4. outpoint -/ i.outpoint ++
    /- 5. scriptCode of the input -/ scriptCode keyHash ++
    /- 6. value of the output spent by this input -/ littleEndian 8 amount ++
    /- 7. nSequence of the input -/ littleEndian 4 i.sequence ++
    /- 8. hashOutputs -/ t.hashOutputs ++
    /- 9. nLocktime -/ littleEndian 4 t.lockTime ++
    /- 10. sighash type -/ littleEndian 4 sighashAll)

end Spec
