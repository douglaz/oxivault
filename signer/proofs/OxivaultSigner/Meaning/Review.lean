import OxivaultSigner.Generated.Pages
import OxivaultSigner.Generated.Review
import OxivaultSigner.Meaning.File
import OxivaultSigner.Spec.Pages
import OxivaultSigner.Spec.Review
import OxivaultSigner.Spec.Signed

/-! # What the Rust values of a review mean -/

open Aeneas Aeneas.Std Result

namespace Meaning

/-- The text of an address: the first `length` places. -/
def text (t : core_rs.address.Text) : List UInt8 := bytes (t.bytes.val.take t.length.val)

def destination : core_rs.review.Destination → Spec.Destination
  | .Change p => .change (path p)
  | .OwnAddress p t => .own (path p) (text t)
  | .Address t => .address (text t)
  | .Data d => .data (bytes d.val)

/-- The DER bytes of a signature: the first `length` places. -/
def signature (s : core_rs.signed.Signature) : List UInt8 := bytes (s.encoded.val.take s.length.val)

/-- Whoever asks the Rust text for its bytes gets this text. -/
def Reads (t : core_rs.address.Text) (text : List UInt8) : Prop :=
  ∃ b, core_rs.address.Text.as_bytes t = ok b ∧ bytes b.val = text

/-- The Rust page says what this page says. It has always six rows, and those that are not used are
empty. -/
structure Says (rust : core_rs.pages.Page) (page : Spec.Page) : Prop where
  title : Reads rust.title page.title
  rows : List.Forall₂ Reads rust.rows.val (page.rows ++ List.replicate (6 - page.rows.length) [])

end Meaning
