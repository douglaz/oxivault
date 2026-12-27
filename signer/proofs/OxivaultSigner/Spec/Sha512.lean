import OxivaultSigner.Spec.Bytes

/-!
# SHA-512

A transcription of FIPS 180-4 (Secure Hash Standard, August 2015). Section numbers refer to it.
Messages are whole bytes.
-/

namespace Spec

namespace Sha512

/-- A 64-bit word. `+` is addition modulo 2^64 (section 2.2.2). -/
abbrev Word := BitVec 64

/-! ## Section 3.2: operations on words -/

/-- Rotation to the right: (x >> n) ∨ (x << (64 - n)). -/
def ROTR (n : Nat) (x : Word) : Word := (x >>> n) ||| (x <<< (64 - n))

def SHR (n : Nat) (x : Word) : Word := x >>> n

/-! ## Section 4.1.3: functions -/

/-- (4.8) -/
def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
/-- (4.9) -/
def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
/-- (4.10), written Σ0 -/
def bigSigma0 (x : Word) : Word := ROTR 28 x ^^^ ROTR 34 x ^^^ ROTR 39 x
/-- (4.11), written Σ1 -/
def bigSigma1 (x : Word) : Word := ROTR 14 x ^^^ ROTR 18 x ^^^ ROTR 41 x
/-- (4.12), written σ0 -/
def smallSigma0 (x : Word) : Word := ROTR 1 x ^^^ ROTR 8 x ^^^ SHR 7 x
/-- (4.13), written σ1 -/
def smallSigma1 (x : Word) : Word := ROTR 19 x ^^^ ROTR 61 x ^^^ SHR 6 x

/-- Section 4.2.3: constants. -/
def K : List Word :=
  [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
   0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
   0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
   0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
   0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
   0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
   0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
   0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
   0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
   0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
   0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
   0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
   0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
   0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
   0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
   0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
   0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
   0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
   0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
   0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- Section 5.3.5: the initial hash value H(0). -/
def initial : List Word :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- Section 5.1.2: the message, a one bit, the fewest zero bits that leave room for 128 bits at the
end of a block of 1024, and the length ℓ in bits. FIPS 180-4 defines this for ℓ < 2^128. -/
def pad (message : List UInt8) : List UInt8 :=
  let zeros := (239 - message.length % 128) % 128
  message ++ [0x80] ++ List.replicate zeros 0 ++ bigEndian 16 (8 * message.length)

/-- Section 5.2.2: a block of 128 bytes as 16 words, highest byte first. -/
def words (block : List UInt8) : List Word :=
  (pieces 8 block).map fun eight => BitVec.ofNat 64 (ofBigEndian eight)

/-- Section 6.4.2, step 1: W_0 to W_15 are the block, and each later word comes from earlier ones. -/
def schedule (block : List UInt8) : List Word :=
  (List.range' 16 64).foldl (init := words block) fun W t =>
    W ++ [smallSigma1 W[t - 2]! + W[t - 7]! + smallSigma0 W[t - 15]! + W[t - 16]!]

/-- The eight working variables a to h. -/
structure Working where
  (a b c d e f g h : Word)

/-- Section 6.4.2, step 3: one round, with K_t and W_t. -/
def round (v : Working) (Kt Wt : Word) : Working :=
  let T1 := v.h + bigSigma1 v.e + Ch v.e v.f v.g + Kt + Wt
  let T2 := bigSigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1, d := v.c, c := v.b, b := v.a, a := T1 + T2 }

/-- Section 6.4.2: the hash value after one more block. -/
def compress (H : List Word) (block : List UInt8) : List Word :=
  let W := schedule block
  -- Step 2
  let start : Working := ⟨H[0]!, H[1]!, H[2]!, H[3]!, H[4]!, H[5]!, H[6]!, H[7]!⟩
  -- Step 3
  let v := (List.range 80).foldl (fun v t => round v K[t]! W[t]!) start
  -- Step 4
  [H[0]! + v.a, H[1]! + v.b, H[2]! + v.c, H[3]! + v.d,
   H[4]! + v.e, H[5]! + v.f, H[6]! + v.g, H[7]! + v.h]

end Sha512

/-- Section 6.4: the digest is the last hash value, highest byte first. -/
def sha512 (message : List UInt8) : List UInt8 :=
  ((pieces 128 (Sha512.pad message)).foldl Sha512.compress Sha512.initial).flatMap fun word =>
    bigEndian 8 word.toNat

end Spec
