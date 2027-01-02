import OxivaultSigner.Spec.Bip39

/-!
# Seed words in a QR code

A transcription of the SeedQR specification of the SeedSigner project. The quotes are from its text.
-/

namespace Spec.SeedQr

/-- "Each index must be exactly four digits, so shorter numbers must be zero-padded". The digits are
ASCII. -/
def fourDigits (number : Nat) : List UInt8 :=
  [number / 1000, number / 100 % 10, number / 10 % 10, number % 10].map fun digit =>
    UInt8.ofNat (0x30 + digit)

/-- "We take the indices of the mnemonic seed phrase and write them in order, one after the next as
one long stream of digits." -/
def standard (entropy : List UInt8) : List UInt8 := (Bip39.numbers entropy).flatMap fourDigits

/-- The data of a Standard SeedQR or of a CompactSeedQR, which is the entropy itself without its
checksum. There are codes of 12 and of 24 words. -/
def IsCode (code entropy : List UInt8) : Prop :=
  (entropy.length = 16 ∨ entropy.length = 32) ∧ (code = standard entropy ∨ code = entropy)

end Spec.SeedQr
