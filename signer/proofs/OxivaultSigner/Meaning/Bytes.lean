import Aeneas

/-!
# What the Rust values mean

The bridge between the translated Rust types and the specification. Each function in this folder reads
a Rust value as the thing it stands for. A wrong definition here would make the theorems say something
else, so these files are part of what has to be read.
-/

open Aeneas Aeneas.Std

namespace Meaning

def byte (b : U8) : UInt8 := UInt8.ofBitVec b.bv

def bytes (s : List U8) : List UInt8 := s.map byte

end Meaning
