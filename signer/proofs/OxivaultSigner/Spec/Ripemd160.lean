import OxivaultSigner.Spec.Sha256

/-!
# RIPEMD-160

A transcription of the definition by its authors: H. Dobbertin, A. Bosselaers, B. Preneel,
"RIPEMD-160: A Strengthened Version of RIPEMD", 1996, appendix A. Messages are whole bytes.
-/

namespace Spec

namespace Ripemd160

/-- A 32-bit word. `+` is addition modulo 2^32. -/
abbrev Word := BitVec 32

/-- `rol_s`: rotation to the left. -/
def rol (s : Nat) (x : Word) : Word := (x <<< s) ||| (x >>> (32 - s))

/-- The nonlinear functions at bit level, for step `j` from 0 to 79. -/
def f (j : Nat) (x y z : Word) : Word :=
  if j ≤ 15 then x ^^^ y ^^^ z
  else if j ≤ 31 then (x &&& y) ||| (~~~x &&& z)
  else if j ≤ 47 then (x ||| ~~~y) ^^^ z
  else if j ≤ 63 then (x &&& z) ||| (y &&& ~~~z)
  else x ^^^ (y ||| ~~~z)

/-- The added constants. -/
def K (j : Nat) : Word :=
  if j ≤ 15 then 0x00000000
  else if j ≤ 31 then 0x5a827999
  else if j ≤ 47 then 0x6ed9eba1
  else if j ≤ 63 then 0x8f1bbcdc
  else 0xa953fd4e

/-- The added constants of the parallel line, written K'. -/
def K' (j : Nat) : Word :=
  if j ≤ 15 then 0x50a28be6
  else if j ≤ 31 then 0x5c4dd124
  else if j ≤ 47 then 0x6d703ef3
  else if j ≤ 63 then 0x7a6d76e9
  else 0x00000000

/-- Selection of the message word: r(0) to r(79), 16 in a row. -/
def r : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
   7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
   3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
   1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
   4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]

/-- Selection of the message word in the parallel line, written r'. -/
def r' : List Nat :=
  [5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
   6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
   15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
   8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
   12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]

/-- Amount of the rotation: s(0) to s(79). -/
def s : List Nat :=
  [11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
   7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
   11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
   11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
   9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]

/-- Amount of the rotation in the parallel line, written s'. -/
def s' : List Nat :=
  [8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
   9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
   9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
   15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
   8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

/-- The initial value h0 to h4. -/
def initial : List Word :=
  [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]

/-- The message, a one bit, zeros, and the length in bits, lowest byte first (as in MD4). -/
def pad (message : List UInt8) : List UInt8 :=
  let zeros := (119 - message.length % 64) % 64
  message ++ [0x80] ++ List.replicate zeros 0 ++ littleEndian 8 (8 * message.length)

/-- A block of 64 bytes as 16 words, lowest byte first. -/
def words (block : List UInt8) : List Word :=
  (pieces 4 block).map fun four => BitVec.ofNat 32 (ofLittleEndian four)

/-- The variables A to E of one line. -/
structure Line where
  (A B C D E : Word)

/-- T := rol_s(A + f(B, C, D) + X + K) + E; A := E; E := D; D := rol_10(C); C := B; B := T. -/
def step (v : Line) (fj : Word → Word → Word → Word) (X K : Word) (s : Nat) : Line :=
  let T := rol s (v.A + fj v.B v.C v.D + X + K) + v.E
  { A := v.E, E := v.D, D := rol 10 v.C, C := v.B, B := T }

/-- The hash value after one more block. -/
def compress (h : List Word) (block : List UInt8) : List Word :=
  let X := words block
  let start : Line := ⟨h[0]!, h[1]!, h[2]!, h[3]!, h[4]!⟩
  let v := (List.range 80).foldl (fun v j => step v (f j) X[r[j]!]! (K j) s[j]!) start
  let v' := (List.range 80).foldl (fun v j => step v (f (79 - j)) X[r'[j]!]! (K' j) s'[j]!) start
  [h[1]! + v.C + v'.D, h[2]! + v.D + v'.E, h[3]! + v.E + v'.A, h[4]! + v.A + v'.B,
   h[0]! + v.B + v'.C]

end Ripemd160

/-- The digest is the last hash value, lowest byte first. -/
def ripemd160 (message : List UInt8) : List UInt8 :=
  ((pieces 64 (Ripemd160.pad message)).foldl Ripemd160.compress Ripemd160.initial).flatMap
    fun word => littleEndian 4 word.toNat

/-! ## Bitcoin's combinations -/

/-- SHA-256 twice. Transaction IDs and signature digests are made with it. -/
def hash256 (message : List UInt8) : List UInt8 := sha256 (sha256 message)

/-- RIPEMD-160 of SHA-256. Public keys and scripts are named by it. -/
def hash160 (message : List UInt8) : List UInt8 := ripemd160 (sha256 message)

end Spec
