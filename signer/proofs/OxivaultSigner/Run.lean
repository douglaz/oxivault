import OxivaultSigner.Examples

/-!
# A run with real keys

The curve here is the specification of the curve, which can be run. The seed is the one of BIP-32's
first test vector. -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal)
open core_rs.psbt (Psbt)
open core_rs.derive (KeyPath)
open core_rs.keys (Wallet WalletKey)
open core_rs.signed (Signature)
open core_rs.review (Review SigningRequest Shown Destination)
open core.result.Result (Ok Err)

namespace Examples

def seed : List UInt8 := (List.range 16).map UInt8.ofNat

section
open Spec.Secp256k1

/-- SEC 1, section 4.1.3, with s as low as BIP-146 wants it. The number k has to be secret and new for
each signature. This one is neither. -/
def signWith (d : Nat) (digest : List UInt8) : List UInt8 :=
  let k := 12345
  let r : Nat := match mul k G with | .infinity => 0 | .affine x _ => x.val % n
  let s := ((k : ZMod n)⁻¹ * (Spec.ofBigEndian digest + r * d)).val
  Spec.bigEndian 32 r ++ Spec.bigEndian 32 (min s (n - s))

/-- `Signed`, for the public key of a private key that the example knows. -/
def signedBy (d : Nat) (key digest signature : List UInt8) : Bool :=
  let r := Spec.ofBigEndian (signature.take 32)
  let s := Spec.ofBigEndian (signature.drop 32)
  Spec.Secp256k1.publicKey d == some key && s ≤ n / 2 && Verifies (mul d G) digest r s

def privateKey (n : Nat) : Nat := ((do
  let m ← Spec.Bip32.master seed
  let k ← Spec.Bip32.derive m (path n).numbers
  some k.k) : Option Nat).getD 0
end

open Spec.Secp256k1 (n) in
def curve : core_rs.curve.Curve Unit where
  sign_schnorr _ _ _ := ok none
  verify_schnorr _ _ _ _ := ok false
  public_key _ secret := ok (Proofs.Laws.answer 33#usize (Spec.Secp256k1.publicKey (Meaning.number secret)))
  add _ secret tweak :=
    let sum := (Meaning.number tweak + Meaning.number secret) % n
    ok (if n ≤ Meaning.number tweak ∨ sum = 0 then none
      else Proofs.Laws.answer 32#usize (some (Spec.bigEndian 32 sum)))
  tweak_public _ key tweak := ok (Proofs.Laws.answer 33#usize
    (Spec.Secp256k1.tweakPublic (Meaning.bytes key.val) (Meaning.number tweak)))
  negate _ secret := ok (Proofs.Laws.answer 32#usize (some (Spec.bigEndian 32 (n - Meaning.number secret))))
  sign _ secret digest := ok (Proofs.Laws.answer 64#usize
    (some (signWith (Meaning.number secret) (Meaning.bytes digest.val))))
  verify _ key digest signature := ok (signedBy (privateKey 1) (Meaning.bytes key.val)
    (Meaning.bytes digest.val) (Meaning.bytes signature.val))

/-- The wallet of the seed. `Master.from_words` makes it from words. -/
def master : Result (core.result.Result core_rs.derive.Master refusal.Refusal) :=
  next (core_rs.derive.PrivateKey.master curve () (bytesOf seed)) fun key =>
    next (core_rs.derive.PrivateKey.fingerprint curve key ()) fun fingerprint =>
      ok (Ok { key, fingerprint })

/-- The public key at a path, and the fingerprint, by the specification. -/
def realKey (n : Nat) : List UInt8 := ((do
  let m ← Spec.Bip32.master seed
  let k ← Spec.Bip32.derive m (path n).numbers
  Spec.Secp256k1.publicKey k.k) : Option (List UInt8)).getD []
def realFingerprint : List UInt8 := ((Spec.Bip32.master seed).map fun m =>
  (Spec.walletOf m).fingerprint).getD []

def realClaim (type n : Nat) : Spec.Pair :=
  ⟨ type, realKey n, Spec.derivation realFingerprint (path n) ⟩

def realCoins : Spec.Transaction :=
  pays [coin (List.replicate 32 9) 7] [⟨ 60000, Spec.p2wpkh (realKey 1) ⟩]
def realPayment : Spec.Transaction :=
  pays [coin realCoins.id 0] [⟨ 20000, shop ⟩, ⟨ 39000, Spec.p2wpkh (realKey 14) ⟩]

/-- A coin of 60,000 satoshis pays 20,000 to the shop and 39,000 back as change. -/
def realFile : Spec.Psbt := { fileFor realPayment with
  inputs := [[previous realCoins, realClaim Spec.inBip32Derivation 1]]
  outputs := [[], [realClaim Spec.outBip32Derivation 14]] }

/-- The review with memory for so many keys. The memory holds the keys of another wallet before. -/
def realReview (p : Spec.Psbt) (space : Nat) := next master fun master =>
  next (parse p.bytes) fun file => do
    let space := (List.replicate space (walletKey 1#u32)).take 128
    let (review, _) ← Review.new curve () master file
      (slice space (by simp [space]))
    ok review

#guard match (next (realReview realFile 3) fun r => Review.output r 1#usize).match with
  | .ok (Ok ⟨ amount, .Change p ⟩) => amount.val == 39000 && p.index.val == 14
  | _ => false
#guard match (realReview realFile 2).match with
  | .ok (Ok r) => r.fee.val == 1000
  | _ => false
#guard refuses (realReview realFile 1) .KeySpaceTooSmall
-- The keys that the memory held before are not the wallet's.
#guard refuses (realReview { realFile with inputs := [realFile.inputs[0]!.take 1 ++
  [⟨ 6, publicKey 1, Spec.derivation realFingerprint (path 1) ⟩]] } 3) .KeyMismatch

/-! The last step: the user approves, and the file is signed. -/

/-- The approved request. Lean works it out once for all the checks in one `#guard`. -/
def approved := next (realReview realFile 3) fun review => Review.decide review .Approve

/-- What signing gives with memory for so many signatures: the answer, and what is in the memory for the
file afterwards. That memory holds 2000 other bytes before. -/
def signs (library : core_rs.curve.Curve Unit) (space : Nat) :=
  next approved fun request => do
    let space := (List.replicate space (signature 0 0)).take 64
    let (answer, _, after) ← SigningRequest.sign library request () (slice space (by simp [space]))
      (bytesOf (List.replicate 2000 0xee))
    ok (Ok (answer, Meaning.bytes after.val))

/-- The signed file, by the specification. -/
def realSigned : Spec.Psbt := realFile.sign [⟨path 1, realKey 1, Spec.p2wpkh (realKey 1)⟩] [Spec.der (signWith (privateKey 1)
  (realPayment.digest (coin realCoins.id 0) (Spec.hash160 (realKey 1)) 60000))]

/-- Signing refuses for this reason, and has not touched the memory. -/
def refusesUntouched (library : core_rs.curve.Curve Unit) (space : Nat) (reason : refusal.Refusal) :
    Bool :=
  match (signs library space).match with
  | .ok (Ok (Err e, after)) => e == reason && after == List.replicate 2000 0xee
  | _ => false

/-- The same library, but it signs like this. -/
def signing (made : Nat → List UInt8 → List UInt8) : core_rs.curve.Curve Unit :=
  { curve with sign := fun _ secret digest => ok (Proofs.Laws.answer 64#usize
      (some (made (Meaning.number secret) (Meaning.bytes digest.val)))) }

#guard (match (signs curve 1).match with
    | .ok (Ok (Ok length, after)) => after.take length.val == realSigned.bytes
    | _ => false) &&
  refusesUntouched curve 0 .SignatureSpaceTooSmall &&
  -- A library that signs with another key, one that signs another digest, one whose s is too high,
  -- and one that does not sign.
  refusesUntouched (signing fun d digest => signWith (d + 1) digest) 1 .BadSignature &&
  refusesUntouched (signing fun d _ => signWith d (List.replicate 32 7)) 1 .BadSignature &&
  refusesUntouched (signing fun d digest => (signWith d digest).take 32 ++ Spec.bigEndian 32
    (Spec.Secp256k1.n - Spec.ofBigEndian ((signWith d digest).drop 32))) 1 .BadSignature &&
  refusesUntouched { curve with sign := fun _ _ _ => ok none } 1 .InvalidKey

/-! ## Words

The sentence is the one of 128 zero bits, from the vectors of BIP-39. -/

def seedFrom (words passphrase : String) :=
  core_rs.words.seed_from_words (bytesOf words.toUTF8.toList) (bytesOf passphrase.toUTF8.toList)

def eleven : String := String.join (List.replicate 11 "abandon ")

#guard refuses (seedFrom (eleven ++ "abandon") "") .WordChecksum
#guard refuses (seedFrom (eleven ++ "aboutt") "") .UnknownWord
#guard refuses (seedFrom (eleven ++ " about") "") .UnknownWord
#guard refuses (seedFrom (eleven ++ "about ") "") .UnknownWord
#guard refuses (seedFrom "" "") .UnknownWord
#guard refuses (seedFrom (eleven ++ "about about") "") .WordCount
#guard refuses (seedFrom (eleven ++ eleven ++ "abandon abandon art art") "") .WordCount
#guard refuses (seedFrom (eleven ++ "about") "\t") .PassphraseCharacter

/-! ## QR codes -/

def codeText (text : String) : Slice U8 := bytesOf text.toUTF8.toList

#guard refuses (core_rs.bbqr.read_header (codeText "B$HP010")) .NotBbqr
#guard refuses (core_rs.bbqr.read_header (codeText "B$HT0100AA")) .CodeNotPsbt
#guard refuses (core_rs.bbqr.data_size .Hex (codeText "AAA")) .CodeDamaged
#guard refuses (core_rs.splitting.Splitter.new (bytesOf (List.replicate 6476 7)) 16#usize)
  .CodesTooLarge

/-- The two inputs have these sequence numbers. The file has the lock height 800,000 as well. -/
def delayed (a b : Nat) := review (fileFor { payment with inputs :=
  [{ coin first.id 1 with sequence := a }, { coin second.id 0 with sequence := b }] } usual.inputs)

/-- The pages between the lock height and the question: this one, or none. -/
def shows (review : Result (core.result.Result Review refusal.Refusal)) (blocks : Option String) : Bool :=
  let titles := ["Block height"] ++ (blocks.map fun _ => "Age of the coins").toList ++ ["Sign this transaction?"]
  let page (n : Usize) := (next review fun r => core_rs.pages.Review.page r n).match
  let at_ (n : Usize) (title : String) := match page n with
    | .ok (Ok p) => Meaning.text p.title == Spec.ascii title &&
        (title != "Age of the coins" || (p.rows.val.map Meaning.text)[2]? == blocks.map Spec.ascii)
    | _ => false
  ([3#usize, 4#usize, 5#usize].zip titles).all fun (n, title) => at_ n title

#guard shows (delayed 1 0) (some "1")
#guard shows (delayed 0xffff 3) (some "65535")
#guard shows (delayed 3 9) (some "9")
#guard shows (delayed 0x80000001 0x8040ffff) none
#guard shows (delayed 0 0x00400000) none
#guard refuses (delayed 0x00400001 0) .RelativeLock
#guard refuses (delayed 5 0x0040ffff) .RelativeLock
#guard refuses (review (fileFor { payment with lockTime := 500000000 } usual.inputs)) .TimeLock

/-- Every refusal needs an example here or in the comparison suite. -/
def reasons : refusal.Refusal → Unit
  | .Truncated | .TrailingBytes | .NonMinimalCompactSize | .NoInputs | .EmptyWitness
  | .TooManyInputs | .TooManyOutputs | .InputScriptNotEmpty | .NoOutputs | .DuplicateInput
  | .RelativeLock | .TimeLock
  | .NoPreviousTransaction | .PreviousTransactionMismatch | .PreviousOutputMissing
  | .AmountTooLarge | .OutputsExceedInputs | .WorthlessCoin | .WitnessUtxoMismatch | .UnexpectedSighashType
  | .InputNotOurs | .TwoClaims | .UnexpectedPath | .KeyMismatch | .ScriptMismatch | .NotAPsbt
  | .TooManyFields | .DuplicateKey | .UnexpectedKeyData | .NoUnsignedTransaction | .MixedVersions | .MissingField | .FieldLength | .InvalidLock | .Modifiable
  | .UnknownPsbtVersion | .NoAddress | .OutOfRange | .Rejected
  | .SignatureCount | .SignatureLength | .AlreadySigned | .OutputTooSmall | .KeySpaceTooSmall
  | .SignatureSpaceTooSmall | .BadSignature
  | .UnknownWord | .WordCount | .WordChecksum | .PassphraseCharacter | .NoWordCode
  | .NotBbqr | .CodeNotPsbt | .CodeDamaged | .CodesTooLarge
  -- Nobody knows a seed or a path that leads to this one. A library that does not sign does.
  | .InvalidKey
  -- The memory of a joiner is too large to be run here. The Rust tests have examples.
  | .CodeOfOtherFile
  -- The descriptor comparisons exercise these with independently encoded extended keys.
  | .DescriptorChecksum | .DescriptorForm | .DescriptorThreshold | .DescriptorOrigin
  | .DescriptorExtendedKey | .DuplicateSigner | .SignerMissing | .SignerRepeated
  | .WitnessScriptMissing | .OpenSharedWallet
  -- The saved approval comparison checks missing bytes and names outside the printable bounds.
  | .ApprovalFile | .ApprovalName => ()

end Examples
