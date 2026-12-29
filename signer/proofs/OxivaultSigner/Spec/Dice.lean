import OxivaultSigner.Spec.Bip39

/-!
# Wallet words from dice

Write each throw as one ASCII digit, with no separators. Hash the digits in their original order.
The shorter sentence uses the first half of the digest. The longer one uses all of it.
-/

namespace Spec.Dice

inductive Length where
  | twelve
  | twentyFour
  deriving DecidableEq

def Length.minimum : Length → Nat
  | .twelve => 50
  | .twentyFour => 99

def Length.entropyBytes : Length → Nat
  | .twelve => 16
  | .twentyFour => 32

def limit : Nat := 256

def isThrow (digit : UInt8) : Bool := 49 ≤ digit.toNat && digit.toNat ≤ 54

/-- A short period covers the entire list, including a final partial repetition. -/
def hasPeriod (rolls : List UInt8) (period : Nat) : Bool :=
  (List.range' period (rolls.length - period)).all fun i => rolls[i]! == rolls[i - period]!

/-- Half the throws for 12 words, or two fifths for 24, is too many of any one face. -/
def tooOften (length : Length) (rolls : List UInt8) (face : UInt8) : Bool :=
  let count := rolls.count face
  match length with
  | .twelve => 2 * count ≥ rolls.length
  | .twentyFour => 5 * count ≥ 2 * rolls.length

def badDice (length : Length) (rolls : List UInt8) : Bool :=
  (List.range' 49 6).any (fun face => tooOften length rolls (UInt8.ofNat face)) ||
    (List.range' 1 6).any (hasPeriod rolls)

def entropy (length : Length) (rolls : List UInt8) : List UInt8 :=
  (Spec.sha256 rolls).take length.entropyBytes

inductive Refusal where
  | tooFew
  | tooMany
  | invalidThrow
  | badDice
  deriving DecidableEq

def check (length : Length) (rolls : List UInt8) : Option Refusal :=
  if rolls.length < length.minimum then some .tooFew
  else if rolls.length > limit then some .tooMany
  else if !(rolls.all isThrow) then some .invalidThrow
  else if badDice length rolls then some .badDice
  else none

def fromThrows (length : Length) (rolls : List UInt8) : Except Refusal (List UInt8) :=
  match check length rolls with
  | some refusal => .error refusal
  | none => .ok (Bip39.sentence (entropy length rolls))

end Spec.Dice
