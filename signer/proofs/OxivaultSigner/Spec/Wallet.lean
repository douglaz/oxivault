import OxivaultSigner.Spec.Address
import OxivaultSigner.Spec.Taproot
import OxivaultSigner.Spec.Bip32
import OxivaultSigner.Spec.Psbt
import OxivaultSigner.Spec.Ripemd160

/-!
# Which scripts are the wallet's own

BIP-84 and BIP-86 define paths and scripts. BIP-32 defines hardened numbers and keys.
BIP-174 and BIP-371 define the fields naming a key and its path.
-/

namespace Spec

/-! ## Paths and keys -/

/-- BIP-84 and BIP-86: `m / purpose' / coin_type' / account' / change / address_index`, where the purpose is 84 or 86
and the coin type is 1, the one of the test networks. -/
structure KeyPath where
  account : Nat
  /-- "Constant 0 is used for external chain and constant 1 for internal chain (also known as change
  addresses)" (BIP-44) -/
  change : Bool
  index : Nat
  taproot : Bool := false

/-- Account identity includes the purpose, even at the same account number. -/
def KeyPath.accountId (p : KeyPath) := (p.taproot, p.account)

/-- BIP-32: an apostrophe marks the numbers from 2^31 on. -/
def hardened (n : Nat) : Nat := 2 ^ 31 + n

def KeyPath.Valid (path : KeyPath) : Prop := path.account < 2 ^ 31 ∧ path.index < 2 ^ 31

/-- BIP-174 and BIP-371, Specification. Derivation fields must agree with the path's purpose. -/
def KeyPath.ForKind (path : KeyPath) (taproot : Bool) : Prop :=
  path.Valid ∧ path.taproot = taproot

abbrev KeyPath.Bip84 (path : KeyPath) := path.ForKind false

def KeyPath.numbers (path : KeyPath) : List Nat :=
  [hardened (if path.taproot then 86 else 84), hardened 1, hardened path.account, if path.change then 1 else 0, path.index]

/-- A public key and its path. -/
structure Key where
  path : KeyPath
  publicKey : List UInt8
  script : List UInt8

/-- What makes something the wallet's own: the fingerprint of the master key, which marks the claims
that are about this wallet, and which keys the wallet has. -/
structure Wallet where
  fingerprint : List UInt8
  HasKey : Key → Prop

/-- Pay to a witness public key hash: `OP_0 <20-byte-key-hash>`, where the hash is the HASH160 of
the public key. -/
def p2wpkh (publicKey : List UInt8) : List UInt8 := [0x00, 0x14] ++ hash160 publicKey

/-- BIP-371, Specification, derivation key data. -/
def originKey (taproot : Bool) (compressed : List UInt8) : List UInt8 :=
  if taproot then compressed.drop 1 else compressed

/-- BIP-86, Address derivation, and BIP-84, Address derivation. -/
def spendingScript (taproot : Bool) (d : Nat) (compressed : List UInt8) : Option (List UInt8) :=
  if taproot then Taproot.script d else some (p2wpkh compressed)

/-- The wallet of a master key, with both the origin and its script. -/
def walletOf (m : Bip32.PrivateKey) : Wallet where
  fingerprint := ((Secp256k1.publicKey m.k).map Bip32.fingerprint).getD []
  HasKey key := ∃ k P, Bip32.derive m key.path.numbers = some k ∧
    Secp256k1.publicKey k.k = some P ∧ key.publicKey = originKey key.path.taproot P ∧
    spendingScript key.path.taproot k.k P = some key.script

/-! ## Receiving -/

/-- BIP-84 and BIP-86 use the external chain for receiving. BIP-32 reserves the numbers
from 2^31 on for hardened children. -/
def receivingPath (taproot : Bool) (account index : Nat) : KeyPath :=
  { taproot, account, change := false, index }

/-- A test-network receiving address is the address of the wallet's script at the given
external path. Account and address numbers must be below 2^31. -/
def ReceivesAt (master : Bip32.PrivateKey) (taproot : Bool) (account index : Nat)
    (text : List UInt8) : Prop :=
  let path := receivingPath taproot account index
  path.Valid ∧ ∃ publicKey script,
    (walletOf master).HasKey ⟨path, publicKey, script⟩ ∧ IsAddress script text

/-! ## Claims in the file -/

/-- `<4 byte fingerprint> <32-bit little endian uint path element>*`, the value of
`PSBT_IN_BIP32_DERIVATION` and `PSBT_OUT_BIP32_DERIVATION`. Their key data is the public key. -/
def derivation (fingerprint : List UInt8) (path : KeyPath) : List UInt8 :=
  fingerprint ++ path.numbers.flatMap (littleEndian 4)

/-- BIP-371, Specification, input and output Taproot BIP32 derivations. -/
def tapDerivation (kind : Nat) : Nat := if kind = 0x06 then 0x16 else 0x07

/-- An origin after separating the leaf count. Data is the compressed key for
BIP-174 and the x-only internal key for BIP-371. -/
structure Claim where
  taproot : Bool
  data : List UInt8
  origin : List UInt8

/-- BIP-371, Specification. In the supported subset the CompactSize leaf
count is one zero byte. The tree check below enforces that constraint. -/
def Pair.claim (kind : Nat) (p : Pair) : Option Claim :=
  if p.type = kind then some ⟨false, p.data, p.value⟩
  else if p.type = tapDerivation kind then some ⟨true, p.data, p.value.drop 1⟩
  else none

/-- Both derivation types share one allowance per map for this fingerprint. -/
def claimsFor (fingerprint : List UInt8) (kind : Nat) (m : Map) : List Claim :=
  (m.filterMap (Pair.claim kind)).filter fun c => c.origin.take 4 == fingerprint

def Wallet.claims (w : Wallet) (m : Map) (kind : Nat) := claimsFor w.fingerprint kind m

/-- BIP-371, Specification, per-input and per-output fields. A leaf count
of zero is encoded as a single zero. Script trees are outside this subset. -/
def Pair.KeyOnly (kind : Nat) (p : Pair) : Prop :=
  (p.type = tapDerivation kind → p.value.take 1 = [0]) ∧
  (if kind = 0x06 then p.type ≠ 0x14 ∧ p.type ≠ 0x15 ∧ p.type ≠ 0x18
   else p.type ≠ 0x06)

/-- BIP-371, Specification, TAP_INTERNAL_KEY has no key data. -/
def internalKey (kind : Nat) : Nat := if kind = 0x06 then 0x17 else 0x05

def Map.KeyOnly (m : Map) (kind : Nat) : Prop := ∀ p ∈ m, p.KeyOnly kind

def Map.Internal (m : Map) (kind : Nat) (taproot : Bool) (data : List UInt8) : Prop :=
  m.Has (internalKey kind) (if taproot then some data else none)

/-- Whose `script` is, by the fields of this type in the map: nobody claims it for this wallet, or
the only claim is for this key, and it is true. -/
def Wallet.Owner (w : Wallet) (m : Map) (type : Nat) (script : List UInt8) : Option Key → Prop
  | none => w.claims m type = [] ∧ m.KeyOnly type
  | some key =>
    w.HasKey key ∧ key.path.Valid ∧
    w.claims m type =
      [⟨key.path.taproot, key.publicKey, derivation w.fingerprint key.path⟩] ∧
    script = key.script ∧ m.KeyOnly type ∧ m.Internal type key.path.taproot key.publicKey

end Spec
