import OxivaultSigner.Spec.Hmac
import OxivaultSigner.Spec.Ripemd160
import OxivaultSigner.Spec.Secp256k1

/-!
# Keys from a seed

A transcription of the private derivation of BIP-32. The quotes are from its text. ser32 and ser256 are
`bigEndian 4` and `bigEndian 32`, parse256 is `ofBigEndian`, and serP(point(k)) is `publicKey k`.
-/

namespace Spec.Bip32

open Secp256k1 (n publicKey)

/-- "We represent an extended private key as (k, c), with k the normal private key, and c the chain
code." -/
structure PrivateKey where
  k : Nat
  c : List UInt8

/-- "Calculate I = HMAC-SHA512(Key = "Bitcoin seed", Data = S). Split I into two 32-byte sequences, IL
and IR. Use parse256(IL) as master secret key, and IR as master chain code. In case parse256(IL) is 0
or parse256(IL) ≥ n, the master key is invalid." -/
def master (S : List UInt8) : Option PrivateKey :=
  let I := hmacSha512 ("Bitcoin seed".toList.map fun c => UInt8.ofNat c.toNat) S
  let IL := ofBigEndian (I.take 32)
  if IL = 0 ∨ n ≤ IL then none else some { k := IL, c := I.drop 32 }

/-- CKDpriv((kpar, cpar), i): "If hardened child: let I = HMAC-SHA512(Key = cpar, Data = 0x00 ||
ser256(kpar) || ser32(i)). If not (normal child): let I = HMAC-SHA512(Key = cpar, Data =
serP(point(kpar)) || ser32(i))." "The returned child key ki is parse256(IL) + kpar (mod n). The returned
chain code ci is IR. In case parse256(IL) ≥ n or ki = 0, the resulting key is invalid." -/
def ckdPriv (parent : PrivateKey) (i : Nat) : Option PrivateKey := do
  let start ← (if 2 ^ 31 ≤ i then some (0x00 :: bigEndian 32 parent.k) else publicKey parent.k)
  let I := hmacSha512 parent.c (start ++ bigEndian 4 i)
  let IL := ofBigEndian (I.take 32)
  let ki := (IL + parent.k) % n
  if n ≤ IL ∨ ki = 0 then none else some { k := ki, c := I.drop 32 }

/-- "CKDpriv(CKDpriv(CKDpriv(m,3H),2),5) as m/3H/2/5" -/
def derive (m : PrivateKey) (path : List Nat) : Option PrivateKey := path.foldlM ckdPriv m

/-- "The first 32 bits of the identifier are called the key fingerprint", and the identifier is the
"Hash160 (RIPEMD160 after SHA256) of the serialized ECDSA public key". -/
def fingerprint (publicKey : List UInt8) : List UInt8 := (hash160 publicKey).take 4

end Spec.Bip32
