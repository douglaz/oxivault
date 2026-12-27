import OxivaultSigner.Spec.Address
import OxivaultSigner.Spec.Wallet

/-!
# Numbers, amounts, paths and data as the user reads them

No standard says this, so it is our own. Texts are lists of ASCII bytes.
-/

namespace Spec

/-! ## Numbers -/

/-- The character for a digit. "0" is 48. -/
def digit (d : Nat) : UInt8 := UInt8.ofNat (48 + d)

/-- A number in decimal, without zeros in front. -/
def decimal (n : Nat) : List UInt8 :=
  if n < 10 then [digit n] else decimal (n / 10) ++ [digit (n % 10)]
decreasing_by omega

/-- The last `count` digits of a number in decimal, with zeros in front if it has fewer. -/
def lastDigits : (count n : Nat) → List UInt8
  | 0, _ => []
  | count + 1, n => lastDigits count (n / 10) ++ [digit (n % 10)]

/-- An amount in bitcoins, always with all eight decimals: 1 BTC is 100,000,000 satoshis. -/
def amountText (satoshis : Nat) : List UInt8 :=
  decimal (satoshis / 100000000) ++ ascii "." ++ lastDigits 8 satoshis ++ ascii " BTC"

/-- A path of BIP-84 or BIP-86 on the test networks, with "h" for the hardened steps. -/
def pathText (path : KeyPath) : List UInt8 :=
  (if path.taproot then ascii "m/86h/1h/" else ascii "m/84h/1h/") ++ decimal path.account ++ ascii "h/" ++
    (if path.change then ascii "1/" else ascii "0/") ++ decimal path.index

/-- Two digits for each byte. -/
def hex (bytes : List UInt8) : List UInt8 :=
  bytes.flatMap fun b => [b.toNat / 16, b.toNat % 16].map fun d => (ascii "0123456789abcdef")[d]!

/-! ## Rows -/

/-- Cuts a list into pieces of `size` items. The last piece may be shorter. -/
def cut {α : Type} (size : Nat) (l : List α) : List (List α) :=
  (List.range ((l.length + size - 1) / size)).map fun i => (l.drop (size * i)).take size

/-- A space after every four characters. -/
def spaced : List UInt8 → List UInt8
  | a :: b :: c :: d :: e :: rest => a :: b :: c :: d :: ascii " " ++ spaced (e :: rest)
  | few => few

end Spec
