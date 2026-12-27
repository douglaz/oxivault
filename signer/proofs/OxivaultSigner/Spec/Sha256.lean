import OxivaultSigner.Spec.Bytes

/-!
# SHA-256

A transcription of FIPS 180-4 (Secure Hash Standard, August 2015). Section numbers refer to it.
Messages are whole bytes.
-/

namespace Spec

namespace Sha256

/-- A 32-bit word. `+` is addition modulo 2^32 (section 2.2.2). -/
abbrev Word := BitVec 32

/-! ## Section 3.2: operations on words -/

/-- Rotation to the right: (x >> n) ∨ (x << (32 - n)). -/
def ROTR (n : Nat) (x : Word) : Word := (x >>> n) ||| (x <<< (32 - n))

def SHR (n : Nat) (x : Word) : Word := x >>> n

/-! ## Section 4.1.2: functions -/

/-- (4.2) -/
def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
/-- (4.3) -/
def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
/-- (4.4), written Σ0 -/
def bigSigma0 (x : Word) : Word := ROTR 2 x ^^^ ROTR 13 x ^^^ ROTR 22 x
/-- (4.5), written Σ1 -/
def bigSigma1 (x : Word) : Word := ROTR 6 x ^^^ ROTR 11 x ^^^ ROTR 25 x
/-- (4.6), written σ0 -/
def smallSigma0 (x : Word) : Word := ROTR 7 x ^^^ ROTR 18 x ^^^ SHR 3 x
/-- (4.7), written σ1 -/
def smallSigma1 (x : Word) : Word := ROTR 17 x ^^^ ROTR 19 x ^^^ SHR 10 x

/-- Section 4.2.2: constants. -/
def K : List Word :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- Section 5.3.3: the initial hash value H(0). -/
def initial : List Word :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Section 5.1.1: the message, a one bit, the fewest zero bits that leave room for 64 bits at the
end of a block of 512, and the length ℓ in bits. FIPS 180-4 defines this for ℓ < 2^64. -/
def pad (message : List UInt8) : List UInt8 :=
  let zeros := (119 - message.length % 64) % 64
  message ++ [0x80] ++ List.replicate zeros 0 ++ bigEndian 8 (8 * message.length)

/-- Section 5.2.1: a block of 64 bytes as 16 words, highest byte first. -/
def words (block : List UInt8) : List Word :=
  (pieces 4 block).map fun four => BitVec.ofNat 32 (ofBigEndian four)

/-- Section 6.2.2, step 1: W_0 to W_15 are the block, and each later word comes from earlier ones. -/
def schedule (block : List UInt8) : List Word :=
  (List.range' 16 48).foldl (init := words block) fun W t =>
    W ++ [smallSigma1 W[t - 2]! + W[t - 7]! + smallSigma0 W[t - 15]! + W[t - 16]!]

/-- The eight working variables a to h. -/
structure Working where
  (a b c d e f g h : Word)

/-- Section 6.2.2, step 3: one round, with K_t and W_t. -/
def round (v : Working) (Kt Wt : Word) : Working :=
  let T1 := v.h + bigSigma1 v.e + Ch v.e v.f v.g + Kt + Wt
  let T2 := bigSigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1, d := v.c, c := v.b, b := v.a, a := T1 + T2 }

/-- Section 6.2.2: the hash value after one more block. -/
def compress (H : List Word) (block : List UInt8) : List Word :=
  let W := schedule block
  -- Step 2
  let start : Working := ⟨H[0]!, H[1]!, H[2]!, H[3]!, H[4]!, H[5]!, H[6]!, H[7]!⟩
  -- Step 3
  let v := (List.range 64).foldl (fun v t => round v K[t]! W[t]!) start
  -- Step 4
  [H[0]! + v.a, H[1]! + v.b, H[2]! + v.c, H[3]! + v.d,
   H[4]! + v.e, H[5]! + v.f, H[6]! + v.g, H[7]! + v.h]

end Sha256

/-- Section 6.2: the digest is the last hash value, highest byte first. -/
def sha256 (message : List UInt8) : List UInt8 :=
  ((pieces 64 (Sha256.pad message)).foldl Sha256.compress Sha256.initial).flatMap fun word =>
    bigEndian 4 word.toNat

end Spec
