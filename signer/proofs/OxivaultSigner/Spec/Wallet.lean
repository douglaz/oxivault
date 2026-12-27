import OxivaultSigner.Spec.Bip32
import OxivaultSigner.Spec.Psbt
import OxivaultSigner.Spec.Ripemd160

/-!
# Which scripts are the wallet's own

Sources: BIP-84 (the paths and the scripts), BIP-32 (hardened numbers and keys), BIP-141 (P2WPKH) and
BIP-174 (the fields that name a key and its path).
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

/-- The derivation field of BIP-174 is only for the BIP-84 branch here. -/
def KeyPath.Bip84 (path : KeyPath) : Prop := path.Valid ∧ path.taproot = false

def KeyPath.numbers (path : KeyPath) : List Nat :=
  [hardened (if path.taproot then 86 else 84), hardened 1, hardened path.account, if path.change then 1 else 0, path.index]

/-- A public key and its path. -/
structure Key where
  path : KeyPath
  publicKey : List UInt8

/-- What makes something the wallet's own: the fingerprint of the master key, which marks the claims
that are about this wallet, and which keys the wallet has. -/
structure Wallet where
  fingerprint : List UInt8
  HasKey : Key → Prop

/-- The wallet of a master key. At each path it has the key that BIP-32 derives there, and no other. -/
def walletOf (m : Bip32.PrivateKey) : Wallet where
  fingerprint := ((Secp256k1.publicKey m.k).map Bip32.fingerprint).getD []
  HasKey key := ∃ k, Bip32.derive m key.path.numbers = some k ∧
    Secp256k1.publicKey k.k = some key.publicKey

/-- Pay to a witness public key hash: `OP_0 <20-byte-key-hash>`, where the hash is the HASH160 of
the public key. -/
def p2wpkh (publicKey : List UInt8) : List UInt8 := [0x00, 0x14] ++ hash160 publicKey

/-! ## Claims in the file -/

/-- `<4 byte fingerprint> <32-bit little endian uint path element>*`, the value of
`PSBT_IN_BIP32_DERIVATION` and `PSBT_OUT_BIP32_DERIVATION`. Their key data is the public key. -/
def derivation (fingerprint : List UInt8) (path : KeyPath) : List UInt8 :=
  fingerprint ++ path.numbers.flatMap (littleEndian 4)

/-- The fields of this type that claim something for this wallet: their value starts with its
fingerprint. -/
def Wallet.claims (w : Wallet) (m : Map) (type : Nat) : List Pair :=
  (m.fields type).filter fun p => p.value.take 4 == w.fingerprint

/-- Whose `script` is, by the fields of this type in the map: nobody claims it for this wallet, or
the only claim is for this key, and it is true. -/
def Wallet.Owner (w : Wallet) (m : Map) (type : Nat) (script : List UInt8) : Option Key → Prop
  | none => w.claims m type = []
  | some key =>
    w.HasKey key ∧ key.path.Bip84 ∧
    w.claims m type =
      [{ type, data := key.publicKey, value := derivation w.fingerprint key.path }] ∧
    script = p2wpkh key.publicKey

end Spec
