import OxivaultSigner.Spec.Digest
import OxivaultSigner.Spec.Psbt

/-!
# The signed file

BIP-174, the role of the signer: it adds signatures to a file and leaves the rest alone.
-/

namespace Spec

/-- `PSBT_IN_PARTIAL_SIG`, a type of the inputs' maps. The key data is the public key. The value is
"the signature as would be pushed to the stack from a scriptSig or witness": the signature in DER,
then one byte for the sighash type (BIP-143, BIP-66). -/
def inPartialSig : Nat := 0x02

def partialSig (publicKey der : List UInt8) : Pair :=
  { type := inPartialSig, data := publicKey, value := der ++ [UInt8.ofNat sighashAll] }

/-! ### DER

SEC 1, section C.8: a signature is `SEQUENCE { r INTEGER, s INTEGER }`. X.690, sections 8.1, 8.3 and
8.9: each value is a byte for its type, a byte for the length of its content, and the content. -/

/-- X.690, section 8.3.2: the "bits of the first octet and bit 8 of the second octet shall not all be
zero", so zeros at the front go while the first bit, which is the sign, stays 0. -/
def shortest : List UInt8 → List UInt8
  | 0 :: b :: rest => if b < 0x80 then shortest (b :: rest) else 0 :: b :: rest
  | number => number

/-- X.690, section 8.3: a positive number, given in bytes, highest first. The type is 2. -/
def derInteger (number : List UInt8) : List UInt8 :=
  let content := shortest (0x00 :: number)
  0x02 :: UInt8.ofNat content.length :: content

/-- A signature that is given as r and s in 32 bytes each. The type of a sequence is 0x30. -/
def der (signature : List UInt8) : List UInt8 :=
  let content := derInteger (signature.take 32) ++ derInteger (signature.drop 32)
  0x30 :: UInt8.ofNat content.length :: content

/-- The file with one more field at the end of each input's map. Everything else is the same. -/
def Psbt.addToInputs (p : Psbt) (fields : List Pair) : Psbt :=
  { p with inputs := List.zipWith (fun m field => m ++ [field]) p.inputs fields }

/-- The file with the signatures. The signature at each position is the one for the input, and for the
public key, at the same position. -/
def Psbt.sign (p : Psbt) (publicKeys signatures : List (List UInt8)) : Psbt :=
  p.addToInputs (List.zipWith partialSig publicKeys signatures)

/-- There is one signature for each input, and no input has one for its key yet. -/
structure Psbt.Signable (p : Psbt) (publicKeys signatures : List (List UInt8)) : Prop where
  oneEach : signatures.length = p.inputs.length
  noneYet : ∀ row ∈ p.inputs.zip publicKeys, ∀ field ∈ row.1,
    ¬ (field.type = inPartialSig ∧ field.data = row.2)

end Spec
