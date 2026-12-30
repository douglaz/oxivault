import OxivaultSigner.Generated.Updater
import OxivaultSigner.Meaning.Bytes
import OxivaultSigner.Spec.Firmware

/-!
# What happens around the updater

The updater has no input or output of its own, so everything that it does is in the calls to it and
their answers. A [`Run`] is any order of calls, with any arguments. It keeps the calls that were
accepted, the oldest first, each with what went in and what came out. A refused call either changes
nothing or takes the updater back to the start, and leaves no trace.
-/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs.updater (Updater Stores Login Install)
open core_rs.image (Image Verifier)

namespace Meaning.Updater

/-- An accepted call. -/
inductive Call where
  /-- A file of this size was opened. -/
  | opened (size : Nat)
  /-- A piece of the file went in, and these words came out for the outer memory: each with its
  place, counted in bytes from the start of the memory. -/
  | took (piece : List UInt8) (stores : List (Nat × List UInt8))
  /-- The file ended, and it was whole. -/
  | closed
  /-- A piece of what the outer memory holds went in, from the start of the image on. -/
  | read (piece : List UInt8)
  /-- The image was checked. This came out for the user to read. -/
  | checked (image : Image)
  /-- The user wants the image. So many attempts at the PIN are left. -/
  | agreed (left : Nat)
  /-- The user wants to use one of the last attempts. -/
  | risked
  /-- The user typed the two parts of the PIN, and this came out for the boot program to try. -/
  | typed (first second : List UInt8) (login : List UInt8)
  /-- The boot program said whether the PIN was right, and how many attempts are left. -/
  | answered (right : Bool) (left : Nat)
  /-- The user gave the last confirmation, and this came out for the boot program to install. -/
  | confirmed (start length : Nat)
  /-- The user stopped. -/
  | cancelled

/-- The words that came out, each with its place. -/
def stores (s : Stores) (words : List U32) : List (Nat × List UInt8) :=
  (words.take s.count.val).mapIdx fun i w => (s.start.val + 4 * i, Spec.littleEndian 4 w.val)

/-- The PIN that came out: as many of the 32 bytes as it says. -/
def login (l : Login) : List UInt8 := bytes (l.pin.val.take l.length.val)

/-- The accepted call, if it was accepted. -/
def record {T E : Type} (answer : core.result.Result T E) (call : T → Call) : List Call :=
  match answer with
  | Ok value => [call value]
  | Err _ => []

variable {V : Type} (inst : Verifier V) (verifier : V)

/-- `Run model calls u`: these calls can have brought an updater to the state `u`. -/
inductive Run (model : core_rs.image.Model) : List Call → Updater → Prop
  | new {u} : Updater.new = ok u → Run model [] u
  | «open» {calls u size answer u'} : Run model calls u → Updater.open u size = ok (answer, u') →
      Run model (calls ++ record answer fun _ => .opened size.val) u'
  | take {calls u piece words answer u' words'} : Run model calls u →
      Updater.take u piece words = ok (answer, u', words') →
      Run model (calls ++ record answer fun s => .took (bytes piece.val) (stores s words'.val)) u'
  | close {calls u answer u'} : Run model calls u → Updater.close u = ok (answer, u') →
      Run model (calls ++ record answer fun _ => .closed) u'
  | read_back {calls u piece answer u'} : Run model calls u →
      Updater.read_back u piece = ok (answer, u') →
      Run model (calls ++ record answer fun _ => .read (bytes piece.val)) u'
  | check {calls u answer u'} : Run model calls u → Updater.check inst u model verifier = ok (answer, u') →
      Run model (calls ++ record answer .checked) u'
  | agree {calls u left answer u'} : Run model calls u → Updater.agree u left = ok (answer, u') →
      Run model (calls ++ record answer fun _ => .agreed left.val) u'
  | use_one {calls u answer u'} : Run model calls u → Updater.use_one u = ok (answer, u') →
      Run model (calls ++ record answer fun _ => .risked) u'
  | typed {calls u first second answer u'} : Run model calls u →
      Updater.typed u first second = ok (answer, u') →
      Run model (calls ++ record answer fun l => .typed (bytes first.val) (bytes second.val) (login l)) u'
  | answered {calls u right left answer u'} : Run model calls u →
      Updater.answered u right left = ok (answer, u') →
      Run model (calls ++ record answer fun _ => .answered right left.val) u'
  | confirm {calls u answer u'} : Run model calls u → Updater.confirm u = ok (answer, u') →
      Run model (calls ++ record answer fun i => .confirmed i.start.val i.length.val) u'
  | cancel {calls u u'} : Run model calls u → Updater.cancel u = ok u' → Run model (calls ++ [.cancelled]) u'

/-- What is assumed about the verifier of the signatures: it comes back, and what it accepts is a
signature by the owner of the key. That it accepts every signature is not assumed. -/
structure VerifierLaw : Prop where
  verify : ∀ key digest signature, inst.verify verifier key digest signature ⦃ accepted =>
    accepted = true → Spec.Firmware.SignedBy
      (Spec.ofBigEndian (bytes (key.val.take 32)), Spec.ofBigEndian (bytes (key.val.drop 32)))
      (bytes digest.val) (bytes signature.val) ⦄

/-! ## What a row of calls amounts to -/

/-- The bytes of the file that went in. -/
def given (calls : List Call) : List UInt8 :=
  calls.flatMap fun | .took piece _ => piece | _ => []

/-- The words that came out for the outer memory. -/
def stored (calls : List Call) : List (Nat × List UInt8) :=
  calls.flatMap fun | .took _ words => words | _ => []

/-- The bytes that came back from the outer memory. -/
def returned (calls : List Call) : List UInt8 :=
  calls.flatMap fun | .read piece => piece | _ => []

/-- How one call changes the file that is being read, which is its size and its bytes so far. -/
def reading (now : Nat × List UInt8) : Call → Nat × List UInt8
  | .opened size => (size, [])
  | .took piece _ => (now.1, now.2 ++ piece)
  | _ => now

/-- The file that is being read: the size that was given last, and all bytes that went in since. -/
def file (calls : List Call) : Nat × List UInt8 := calls.foldl reading (0, [])

/-- Only pieces of the file. -/
def Takes (calls : List Call) : Prop := ∀ c ∈ calls, ∃ piece words, c = .took piece words
/-- Only pieces of the memory. -/
def Returns (calls : List Call) : Prop := ∀ c ∈ calls, ∃ piece, c = .read piece
/-- Only attempts at the PIN that were wrong, and what the user agreed to before them. -/
def Tries (calls : List Call) : Prop :=
  ∀ c ∈ calls, c = .risked ∨ (∃ f s l, c = .typed f s l) ∨ ∃ left, c = .answered false left

open Spec.Firmware in
/-- The two images are the same, or their signed parts are two different texts with the same hash, which
nobody has ever seen. -/
def Same (image other : List UInt8) : Prop :=
  image = other ∨ image.length = other.length ∧ signed image ≠ signed other ∧
    digest image = digest other

/-- The device named by the caller, as used by the specification. -/
def device : core_rs.image.Model → Spec.Firmware.Model
  | .Q => .q
  | .Mk4 => .mk4

open Spec.Firmware in
/-- The device may start this image, and the owner of a known key has signed it. -/
structure Sound (model : core_rs.image.Model) (image : List UInt8) (said : Image) : Prop where
  device : ForThisDevice (device model) image
  /-- Its key is one of those that the boot program knows, and the signature is by this key. -/
  signature : ∃ known : key image < keys.length,
    SignedBy (keys[key image]'known) (digest image) (signature image)
  /-- What anybody can sign does not lock out the official firmware. -/
  no_lock : ¬ (key image = 0 ∧ ForbidsOlder image)
  /-- The user reads what the header says. -/
  key : said.key.val = key image
  length : said.length.val = image.length
  version : bytes said.version.val = part image (0x3F80 + 12) 8
  date : bytes said.date.val = part image (0x3F80 + 4) 8
  forbids_older : said.forbids_older = true ↔ ForbidsOlder image

open Spec.Firmware in
/-- These calls end with an image that is ready for the user to read about: a file was opened and went in
from its first byte to its last, all words of its image went out to their places, and what came back is
this image and is sound. `back` is what came back. -/
def Ready (model : core_rs.image.Model) (calls : List Call) (back : List UInt8) (said : Image) : Prop :=
  ∃ before size takes reads image,
    calls = before ++ .opened size :: takes ++ .closed :: reads ++ [.checked said] ∧
    Takes takes ∧ Returns reads ∧ (given takes).length = size ∧ Holds (given takes) image ∧
    stored takes = layout image (image.length / 4) ∧ returned reads = back ∧ Same back image ∧
    Sound model back said

/-- The boot program has just said that so many attempts are left. -/
inductive Left : Call → Nat → Prop
  | first (left) : Left (.agreed left) left
  | wrong (left) : Left (.answered false left) left

/-- What allows one attempt at the PIN. -/
inductive Allowed : List Call → Prop
  | many {c left} : Left c left → Spec.Firmware.few ≤ left → Allowed [c]
  | risked {c left} : Left c left → left < Spec.Firmware.few → Allowed [c, .risked]

end Meaning.Updater
