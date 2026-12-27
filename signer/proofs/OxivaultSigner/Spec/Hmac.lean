import OxivaultSigner.Spec.Sha512

/-!
# HMAC and PBKDF2 with SHA-512

Transcriptions of RFC 2104 (HMAC) and of RFC 8018 (PKCS #5 version 2.1), section 5.2 (PBKDF2).
-/

namespace Spec

/-- The bytes of `a` and `b`, one by one, in an exclusive or. -/
def xorBytes (a b : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) a b

namespace Hmac

/-- "B the byte-length of such blocks", which is 128 for SHA-512 (FIPS 180-4, figure 1). -/
def B : Nat := 128

/-- "ipad = the byte 0x36 repeated B times" -/
def ipad : List UInt8 := List.replicate B 0x36
/-- "opad = the byte 0x5C repeated B times" -/
def opad : List UInt8 := List.replicate B 0x5c

/-- RFC 2104, section 2: "Applications that use keys longer than B bytes will first hash the key using
H", and step 1: "append zeros to the end of K to create a B byte string". -/
def blockOf (K : List UInt8) : List UInt8 :=
  let K := if B < K.length then sha512 K else K
  K ++ List.replicate (B - K.length) 0

end Hmac

/-- RFC 2104, section 2: "H(K XOR opad, H(K XOR ipad, text))", where a comma puts one string behind the
other. -/
def hmacSha512 (K text : List UInt8) : List UInt8 :=
  sha512 (xorBytes (Hmac.blockOf K) Hmac.opad ++
    sha512 (xorBytes (Hmac.blockOf K) Hmac.ipad ++ text))

namespace Pbkdf2

/-- "U_1 = PRF (P, S || INT (i)), U_2 = PRF (P, U_1), ... U_c = PRF (P, U_{c-1})", where "INT (i) is a
four-octet encoding of the integer i, most significant octet first". Here `U P S i j` is U_(j+1). -/
def U (P S : List UInt8) (i : Nat) : Nat → List UInt8
  | 0 => hmacSha512 P (S ++ bigEndian 4 i)
  | j + 1 => hmacSha512 P (U P S i j)

/-- "F (P, S, c, i) = U_1 \xor U_2 \xor ... \xor U_c" -/
def F (P S : List UInt8) (c i : Nat) : List UInt8 :=
  (List.range' 1 (c - 1)).foldl (fun T j => xorBytes T (U P S i j)) (U P S i 0)

/-- "hLen denotes the length in octets of the pseudorandom function output" -/
def hLen : Nat := 64

end Pbkdf2

/-- RFC 8018, section 5.2: with l = CEIL (dkLen / hLen), the first dkLen octets of T_1 || ... || T_l,
where T_i = F (P, S, c, i). The iteration count c is a positive integer. -/
def pbkdf2 (P S : List UInt8) (c dkLen : Nat) : List UInt8 :=
  let l := (dkLen + Pbkdf2.hLen - 1) / Pbkdf2.hLen
  ((List.range' 1 l).flatMap fun i => Pbkdf2.F P S c i).take dkLen

end Spec
