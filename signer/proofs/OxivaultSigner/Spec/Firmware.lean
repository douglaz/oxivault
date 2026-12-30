import OxivaultSigner.Spec.Digest
import OxivaultSigner.Spec.Secp256k1

/-!
# Firmware files for the Coldcard Q and Mk4

What a file must be, and what the image in it must be. The boot program and the vendor's file format
are not standards with section numbers, so each fact names where it is from. The report has the same
list, with what a wrong one would do.
-/

namespace Spec.Firmware

/-- `count` bytes, from this place on. -/
def part (bytes : List UInt8) (place count : Nat) : List UInt8 := (bytes.drop place).take count

/-- The number in the four bytes from this place on, the lowest byte first. -/
def number (bytes : List UInt8) (place : Nat) : Nat := ofLittleEndian (part bytes place 4)

/-! ## The check sum: CRC-32

IEEE 802.3, section 3.2.9, as a DFU file has it: the bits of a byte come in from the lowest on, the
first remainder is all ones, and the last one is not inverted (USB DFU 1.1, appendix B). -/

/-- One bit goes out at the low end. If it is a one, the polynomial is subtracted. -/
def shift (rest : BitVec 32) : BitVec 32 :=
  if rest.getLsbD 0 then (rest >>> 1) ^^^ 0xEDB88320#32 else rest >>> 1

def crc (bytes : List UInt8) : BitVec 32 :=
  bytes.foldl (fun rest byte => shift^[8] (rest ^^^ byte.toBitVec.setWidth 32)) 0xFFFFFFFF#32

/-! ## The file: DfuSe

ST UM0391, "DfuSe file format specification": 11 bytes about the file, 274 about the target, 8 about its
element, the element, and 16 bytes at the end. The vendor's files have one target with one element. -/

/-- Everything in a file that is not the image. -/
def around : Nat := 11 + 274 + 8 + 16

/-- Where the program is in the flash. The boot program is before it. -/
def flash : Nat := 0x08020000

/-- `file` is a DfuSe file with one element, which is `image` and belongs to the place of the program. -/
structure Holds (file image : List UInt8) : Prop where
  size : file.length = image.length + around
  inside : part file 293 image.length = image
  /-- "DfuSe", and version 1. -/
  signature : part file 0 6 = [0x44, 0x66, 0x75, 0x53, 0x65, 1]
  /-- The size of the file without its last 16 bytes. -/
  file_size : number file 6 = file.length - 16
  targets : part file 10 1 = [1]
  /-- "Target". -/
  target : part file 11 6 = [0x54, 0x61, 0x72, 0x67, 0x65, 0x74]
  /-- The size of the target after its own 274 bytes. -/
  target_size : number file 277 = 8 + image.length
  elements : number file 281 = 1
  place : number file 285 = flash
  element_size : number file 289 = image.length
  /-- The version of the end, 0x011A, then "UFD", and the length of the end. -/
  ending : part file (file.length - 10) 6 = [0x1A, 0x01, 0x55, 0x46, 0x44, 16]
  sum : number file (file.length - 4) = (crc (file.take (file.length - 4))).toNat

/-! ## The image

CatCard's `catcard-fwhdr` at commit b5da58f describes the header, which is at 0x3f80 in the image. The
official files and the boot program agree with it in the emulator. -/

def magic (image : List UInt8) : Nat := number image 0x3F80
def key (image : List UInt8) : Nat := number image (0x3F80 + 20)
def length (image : List UInt8) : Nat := number image (0x3F80 + 24)
def flags (image : List UInt8) : Nat := number image (0x3F80 + 28)
def devices (image : List UInt8) : Nat := number image (0x3F80 + 32)
def signature (image : List UInt8) : List UInt8 := part image 0x3FC0 64

/-- Everything in the image but the signature. -/
def signed (image : List UInt8) : List UInt8 := image.take 0x3FC0 ++ image.drop 0x4000

/-- What the signature is about. -/
def digest (image : List UInt8) : List UInt8 := hash256 (signed image)

/-- With bit 0 of the flags, the boot program never again takes an image with an older date. -/
def ForbidsOlder (image : List UInt8) : Prop := (flags image).testBit 0 = true

/-- The device that will install the image. -/
inductive Model where
  | q
  | mk4

/-- The position of the device's bit in the signed header. -/
def Model.compatibilityBit : Model → Nat
  | .q => 4
  | .mk4 => 3

/-- The header says that the boot program may start this image on the given device. -/
structure ForThisDevice (model : Model) (image : List UInt8) : Prop where
  magic : magic image = 0xCC001234
  length : length image = image.length
  shortest : 0x40000 ≤ image.length
  longest : image.length ≤ 0x1E0000
  step : 512 ∣ image.length
  device : (devices image).testBit model.compatibilityBit = true

/-- The public keys that the boot program knows, x and then y. Everybody has the private key of the
first one. -/
def keys : List (Nat × Nat) := [
  (0xb4cb4126f7e16cf38ff2b4711dfb23010d76d666a78aa36c9b53f9f67b581805,
   0x580b3be931c49fb844043c1196080f478125ed377a239e4aafb71838ba3804da),
  (0xd6a2c81d1c815edfa60c296db8578f8d5e296992ced178c17b20d7317ba196b5,
   0x3def1b0caa791ac34558c4c88a2debfffe9b8201875f5ebc96a5e54fc768fe9f),
  (0x42ef660156c4cf95f4b5f038641126c59939c166320612144c259c68358cd3ba,
   0x2478de8c52abdf6cb8bf097803bb633a1101d90ea47a738fbf183b7ff00a7bc8),
  (0x67605456820cecc51dbc820816c139eff5bfba327cce5fe3741e62d7e9fcc54c,
   0x8ae8118dc3adc21392294f2aead2f8a4c4d57cfe1205453b54895907dad6d788),
  (0x43b1cf37d27c891f5bfeacf3ba33fc9581d9e7dd2595ef14ddef97bb33f3d8a7,
   0x342b7a97bab3aa73e79d4132d8fca11766b50bfe63402189c9927b8e72df0b59),
  (0xd05cdc761630dd30c280f156265ca861d74f6969e5b8573d35e22a58ddce9ac6,
   0x45a91c2b0c01fc8ebf3f5113807e7c13d54f4b5e9b4c9bd59e1dd8e0adc04622)]

/-- SEC 1, section 4.1.4. Unlike Bitcoin, the boot program takes the higher s as well. -/
def SignedBy (key : Nat × Nat) (digest signature : List UInt8) : Prop :=
  key.1 < Secp256k1.p ∧ key.2 < Secp256k1.p ∧
    Secp256k1.OnCurve key.1 key.2 ∧ Secp256k1.Verifies (.affine key.1 key.2) digest
      (ofBigEndian (signature.take 32)) (ofBigEndian (signature.drop 32))

example (key : Nat × Nat) (digest signature : List UInt8) (h : SignedBy key digest signature) :
    key.1 < Secp256k1.p ∧ key.2 < Secp256k1.p :=
  ⟨h.1, h.2.1⟩

/-! ## The outer memory

The boot program finds the image by its distance from the start of the memory, and not by an address. -/

/-- Where the updater puts the image. -/
def start : Nat := 0x400000
/-- The memory has 8 MB, and the last 2 KB belong to the boot program. -/
def room : Nat := 8 * 1024 * 1024 - 2048

/-- The first `count` whole words of `image` at their places: one after the other, from the start on. -/
def layout (image : List UInt8) (count : Nat) : List (Nat × List UInt8) :=
  (List.range count).map fun i => (start + 4 * i, part image (4 * i) 4)

/-! ## The PIN -/

/-- One of the two parts of a PIN: 2 to 6 decimal digits, as letters. -/
def IsPart (digits : List UInt8) : Prop :=
  2 ≤ digits.length ∧ digits.length ≤ 6 ∧ ∀ d ∈ digits, 0x30 ≤ d ∧ d ≤ 0x39

/-- From here on, the user agrees to every attempt. -/
def few : Nat := 8

end Spec.Firmware
