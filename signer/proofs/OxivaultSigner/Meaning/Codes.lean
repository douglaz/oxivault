import OxivaultSigner.Generated.Codes
import OxivaultSigner.Meaning.Bytes
import OxivaultSigner.Spec.Bbqr

/-! # How a part holds its bytes -/

namespace Meaning

def encoding : core_rs.bbqr.Encoding → Spec.Encoding
  | .Hex => .hex
  | .Base32 => .base32
  | .Zlib => .zlib

end Meaning
