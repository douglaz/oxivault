import OxivaultSigner.Spec.Ripemd160

/-!
# Addresses of the test networks

Sources: BIP-173 (Bech32), BIP-350 (Bech32m) and BIP-141 (which scripts are witness programs). The
older Base58Check form has no BIP. It is described in the Bitcoin protocol documentation.

Values from 0 to 31 are `Nat`, texts are lists of ASCII bytes.
-/

namespace Spec

def ascii (text : String) : List UInt8 := text.toList.map fun c => UInt8.ofNat c.toNat

/-! ## Bech32: the reference code in BIP-173 -/

/-- `CHARSET` -/
def bech32Charset : List UInt8 := ascii "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

/-- `GEN` -/
def bech32Generator : List (BitVec 32) :=
  [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]

/-- One round of the loop over the values in `bech32_polymod`. -/
def polymodStep (chk : BitVec 32) (v : Nat) : BitVec 32 :=
  let b : BitVec 32 := chk >>> 25
  let chk : BitVec 32 := ((chk &&& 0x1ffffff) <<< 5) ^^^ BitVec.ofNat 32 v
  (List.range 5).foldl
    (fun chk i => if b.getLsbD i then chk ^^^ bech32Generator[i]! else chk) chk

/-- `bech32_polymod(values)` -/
def polymod (values : List Nat) : BitVec 32 := values.foldl polymodStep 1

/-- `bech32_hrp_expand(s)` -/
def hrpExpand (hrp : List UInt8) : List Nat :=
  hrp.map (fun x => x.toNat / 2 ^ 5) ++ [0] ++ hrp.map (fun x => x.toNat % 2 ^ 5)

/-- `bech32_create_checksum(hrp, data)`. BIP-350 puts another constant in the place of 1. -/
def bech32Checksum (const : BitVec 32) (hrp : List UInt8) (data : List Nat) : List Nat :=
  let polymod := polymod (hrpExpand hrp ++ data ++ [0, 0, 0, 0, 0, 0]) ^^^ const
  (List.range 6).map fun i => ((polymod >>> (5 * (5 - i))) &&& 31).toNat

/-- The human-readable part, the separator "1", then the data and the checksum as characters. -/
def bech32 (const : BitVec 32) (hrp : List UInt8) (data : List Nat) : List UInt8 :=
  hrp ++ ascii "1" ++ (data ++ bech32Checksum const hrp data).map fun v => bech32Charset[v]!

/-! ## Addresses of witness programs (BIP-173, "Segwit address format") -/

/-- The bits of a byte, "most significant bit first". -/
def bits (b : UInt8) : List Nat := (List.range 8).map fun i => b.toNat / 2 ^ (7 - i) % 2

/-- "Re-arrange those bits into groups of 5, and pad with zeroes at the end if needed." -/
def fiveBitGroups (program : List UInt8) : List Nat :=
  let all := program.flatMap bits
  let padded := all ++ List.replicate ((5 - all.length % 5) % 5) 0
  (pieces 5 padded).map fun group => group.foldl (fun value bit => 2 * value + bit) 0

/-- BIP-350: Bech32 for version 0, Bech32m for the others. -/
def segwitConstant (version : Nat) : BitVec 32 := if version = 0 then 1 else 0x2bc830a3

/-- "tb" is the human-readable part for the test networks. -/
def segwitAddress (version : Nat) (program : List UInt8) : List UInt8 :=
  bech32 (segwitConstant version) (ascii "tb") (version :: fiveBitGroups program)

/-! ## Base58Check -/

def base58Alphabet : List UInt8 :=
  ascii "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

/-- The digits of a number to base 58, highest first. -/
def base58Digits (n : Nat) : List Nat :=
  if n = 0 then [] else base58Digits (n / 58) ++ [n % 58]
decreasing_by omega

/-- The bytes as one number, with a "1" for each zero byte in front. -/
def base58 (bytes : List UInt8) : List UInt8 :=
  (bytes.takeWhile (· == 0)).map (fun _ => base58Alphabet[0]!) ++
    (base58Digits (ofBigEndian bytes)).map fun d => base58Alphabet[d]!

/-- The first four bytes of the double SHA-256 follow the payload. -/
def base58Check (payload : List UInt8) : List UInt8 := base58 (payload ++ (hash256 payload).take 4)

/-! ## Which script has which address -/

/-- Pay to a public key hash: `OP_DUP OP_HASH160 <20 bytes> OP_EQUALVERIFY OP_CHECKSIG` -/
def p2pkh (hash : List UInt8) : List UInt8 := [0x76, 0xa9, 0x14] ++ hash ++ [0x88, 0xac]

/-- Pay to a script hash: `OP_HASH160 <20 bytes> OP_EQUAL` -/
def p2sh (hash : List UInt8) : List UInt8 := [0xa9, 0x14] ++ hash ++ [0x87]

/-- A witness program: the version (`OP_0`, `OP_1` to `OP_16`), then the program after its length. -/
def witnessScript (version : Nat) (program : List UInt8) : List UInt8 :=
  [UInt8.ofNat (if version = 0 then 0 else 0x50 + version), UInt8.ofNat program.length] ++ program

/-- BIP-141: versions 0 to 16, programs of 2 to 40 bytes, and for version 0 only 20 or 32. -/
def ValidProgram (version : Nat) (program : List UInt8) : Prop :=
  version ≤ 16 ∧ 2 ≤ program.length ∧ program.length ≤ 40 ∧
  (version = 0 → program.length = 20 ∨ program.length = 32)

/-- `text` is the address of `script` on the test networks. -/
def IsAddress (script text : List UInt8) : Prop :=
  (∃ hash, hash.length = 20 ∧ script = p2pkh hash ∧ text = base58Check (0x6f :: hash)) ∨
  (∃ hash, hash.length = 20 ∧ script = p2sh hash ∧ text = base58Check (0xc4 :: hash)) ∨
  (∃ version program, ValidProgram version program ∧ script = witnessScript version program ∧
    text = segwitAddress version program)

end Spec
