import OxivaultSigner.Generated.File
import OxivaultSigner.Meaning.Curve
import OxivaultSigner.Spec.Wallet

/-! # What the Rust values of a file and of the wallet mean -/

open Aeneas Aeneas.Std

namespace Meaning

def output (o : core_rs.transactions.Output) : Spec.Output :=
  { amount := o.amount.val, script := bytes o.script.val }

/-- An input of the transaction to sign has no script. -/
def input (i : core_rs.transactions.Input) : Spec.Input :=
  { txid := bytes i.txid.val, vout := i.vout.val, script := [], sequence := i.sequence.val }

def key (k : core_rs.keys.WalletKey) : Spec.Key :=
  { path := path k.path, publicKey := Spec.originKey k.path.taproot (bytes k.public_key.val),
    script := if k.path.taproot then bytes k.tap_script.val else Spec.p2wpkh (bytes k.public_key.val) }

/-- The Rust code holds a list of keys. `Proofs/Claims.lean` shows that for the file at hand this is as
good as the wallet of the master key. -/
def wallet (w : core_rs.keys.Wallet) : Spec.Wallet :=
  { fingerprint := bytes w.fingerprint.val, HasKey := (· ∈ w.keys.val.map key) }

end Meaning
