/-!
# Numbers as bytes
-/

namespace Spec

/-- `n` in `count` bytes, lowest byte first. Whatever does not fit is dropped. -/
def littleEndian : (count n : Nat) → List UInt8
  | 0, _ => []
  | count + 1, n => UInt8.ofNat (n % 256) :: littleEndian count (n / 256)

/-- `n` in `count` bytes, highest byte first. Whatever does not fit is dropped. -/
def bigEndian (count n : Nat) : List UInt8 := (littleEndian count n).reverse

/-- The number that `bytes` are, lowest byte first. -/
def ofLittleEndian : List UInt8 → Nat
  | [] => 0
  | b :: bytes => b.toNat + 256 * ofLittleEndian bytes

/-- The number that `bytes` are, highest byte first. -/
def ofBigEndian (bytes : List UInt8) : Nat := ofLittleEndian bytes.reverse

/-- Cuts a list into pieces of `size` items. An incomplete last piece is left out. -/
def pieces {α : Type} (size : Nat) (l : List α) : List (List α) :=
  (List.range (l.length / size)).map fun i => (l.drop (size * i)).take size

end Spec
