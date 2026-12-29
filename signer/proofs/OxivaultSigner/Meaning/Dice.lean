import OxivaultSigner.Meaning.Bytes
import OxivaultSigner.Spec.Bytes

/-! The letters of each word are kept as one big-endian number with zero padding. -/

namespace Meaning

open Aeneas.Std

def diceWord (word : U64) : List UInt8 :=
  (Spec.bigEndian 8 word.val).filter (· != 0)

def diceSentence (count : Nat) (words : List U64) : List UInt8 :=
  List.intercalate [0x20] ((words.take count).map diceWord)

end Meaning
