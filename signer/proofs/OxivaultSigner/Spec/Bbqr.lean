import OxivaultSigner.Spec.Texts

/-!
# Files as a series of QR codes

Sources: `BBQr.md` by Coinkite, "Better Bitcoin QR", for the header and for the rules about the parts,
and RFC 4648, sections 6 and 8, for Base32 and Base16. What compression does is not described here: to
this specification, a compressed file is a file like any other.
-/

namespace Spec

/-! ## Letters for bytes -/

/-- RFC 4648, table 3 -/
def base32Alphabet : List UInt8 := ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"

/-- RFC 4648, section 6: groups of five bits, "with the most-significant-bit first", and "zero bits are
added (on the right)" to the last one. BBQr: the padding character "=" "must be omitted". -/
def base32 (data : List UInt8) : List UInt8 := (fiveBitGroups data).map fun v => base32Alphabet[v]!

/-- RFC 4648, table 5 -/
def base16Alphabet : List UInt8 := ascii "0123456789ABCDEF"

/-- RFC 4648, section 8: two characters for each byte, the higher four bits first. -/
def base16 (data : List UInt8) : List UInt8 :=
  data.flatMap fun b => [b.toNat / 16, b.toNat % 16].map fun v => base16Alphabet[v]!

/-- "one char of data encoding" -/
inductive Encoding where
  /-- "HEX (capitalized hex digits, 4-bits each)" -/
  | hex
  | base32
  /-- "Zlib compressed (wbits=10, no header) then Base32" -/
  | zlib
deriving DecidableEq

def Encoding.letter : Encoding → List UInt8
  | hex => ascii "H"
  | base32 => ascii "2"
  | zlib => ascii "Z"

def Encoding.write : Encoding → List UInt8 → List UInt8
  | hex => base16
  | base32 | zlib => Spec.base32

/-! ## The header -/

/-- "Two digits of base 36" -/
def base36 (n : Nat) : List UInt8 :=
  [n / 36, n % 36].map fun d => (ascii "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ")[d]!

/-- The text of one QR code: "fixed header for this protocol", "one char of data encoding", "one char
file type", "total number of QR codes", "which QR code this is in the sequence", then the data. -/
def bbqrPart (encoding : Encoding) (type : List UInt8) (total index : Nat) (data : List UInt8) :
    List UInt8 :=
  ascii "B$" ++ encoding.letter ++ type ++ base36 total ++ base36 index ++ encoding.write data

/-- "PSBT file" -/
def psbtType : List UInt8 := ascii "P"

/-! ## The series -/

/-- How a file may be cut. -/
structure Blocks (blocks : List (List UInt8)) : Prop where
  some_block : blocks ≠ []
  /-- "we support up to 1295 (ZZ in base 36) parts" -/
  most : blocks.length ≤ 1295
  /-- Our own rule. A part without data says nothing. -/
  not_empty : ∀ b ∈ blocks, b ≠ []
  /-- "All blocks must be equal length, except for the last one." -/
  equal : ∀ i j a b, blocks[i]? = some a → blocks[j]? = some b →
    i + 1 < blocks.length → j + 1 < blocks.length → a.length = b.length
  /-- The last one is "the runt". -/
  runt : ∀ i j a b, blocks[i]? = some a → blocks[j]? = some b →
    i + 1 < blocks.length → j + 1 = blocks.length → b.length ≤ a.length

/-- The texts of all QR codes for a file that is cut into these blocks. "All blocks must specify the
same encoding, file type and number of blocks." -/
def series (encoding : Encoding) (type : List UInt8) (blocks : List (List UInt8)) :
    List (List UInt8) :=
  blocks.mapIdx fun i block => bbqrPart encoding type blocks.length i block

end Spec
