import OxivaultSigner.Spec.Bip32
import OxivaultSigner.Spec.Review
import OxivaultSigner.Spec.Signed

/-!
# Shared test-network wallets

BIP-380 defines a key origin with an eight-character fingerprint and a path, and an eight-character
checksum following a hash sign. BIP-383 defines "sortedmulti(k,KEY,KEY,...,KEY)" and sorts the
derived keys. BIP-389 expands "/<0;1>/*" into the receiving and change branches in that order.
A wallet here has two to five keys and requires at least two signatures.
-/

namespace Spec.Shared

def ascii (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

/-- The descriptor encoding is over ASCII, including the space at the end of this alphabet. -/
def inputAlphabet : List UInt8 :=
  ascii ("0123456789()[],'/*abcdefgh@:$%{}" ++
    "IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~ijklmnopqrstuvwxyzABCDEFGH`#\"\\ ")

def checksumAlphabet : List UInt8 := ascii "qpzry9x8gf2tvdw0s3jn54khce6mua7l"

private def checksumSymbols : List Nat → List Nat
  | a :: b :: c :: rest => a % 32 :: b % 32 :: c % 32 ::
      (a / 32 * 9 + b / 32 * 3 + c / 32) :: checksumSymbols rest
  | [a, b] => [a % 32, b % 32, a / 32 * 3 + b / 32]
  | [a] => [a % 32, a / 32]
  | [] => []

private def polymod (sum symbol : Nat) : Nat :=
  let generators := [0xf5dee51989, 0xa9fdca3312, 0x1bab10e32d, 0x3706b1677a, 0x644d626ffd]
  generators.zipIdx.foldl
    (fun acc (g, bit) => if (sum >>> 35).testBit bit then acc ^^^ g else acc)
    (((sum % (2 ^ 35)) <<< 5) ^^^ symbol)

/-- BIP-380 groups the input characters in threes and adds eight zero symbols to the polynomial. -/
def checksum (body : List UInt8) : Option (List UInt8) := do
  let positions ← body.mapM fun ch => inputAlphabet.idxOf? ch
  let sum := ((checksumSymbols positions ++ List.replicate 8 0).foldl polymod 1) ^^^ 1
  (List.range 8).mapM fun i => checksumAlphabet[(sum >>> (5 * (7 - i))) % 32]?

def base58Alphabet : List UInt8 := ascii "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

def base58 (text : List UInt8) : Option Nat := do
  let digits ← text.mapM fun ch => base58Alphabet.idxOf? ch
  pure (digits.foldl (fun n digit => 58 * n + digit) 0)

/-- BIP-32 serialization: version, depth, parent fingerprint, child number, chain code, public key.
The Base58 checksum uses the first four bytes of the double SHA-256 of those 78 bytes. -/
structure ExtendedPublicKey where
  point : List UInt8
  chain : List UInt8
  depth : Nat
  parent : List UInt8
  child : Nat
  deriving DecidableEq

def tpub (text : List UInt8) : Option ExtendedPublicKey := do
  let number ← base58 text
  if text.length ≠ 111 ∨ number ≥ 256 ^ 82 then none else
  let all := bigEndian 82 number
  let bytes := all.take 78
  if bytes.take 4 ≠ [0x04, 0x35, 0x87, 0xcf] ∨ all.drop 78 ≠ (hash256 bytes).take 4 then none else
  some {
    point := bytes.drop 45
    chain := (bytes.drop 13).take 32
    depth := ofBigEndian ((bytes.drop 4).take 1)
    parent := (bytes.drop 5).take 4
    child := ofBigEndian ((bytes.drop 9).take 4) }

structure PublicChild where
  point : List UInt8
  chain : List UInt8

/-- BIP-32 CKDpub is defined only for normal children. A tweak outside the scalar range or
a sum at infinity gives no key. -/
def ckdPub (parent : PublicChild) (i : Nat) : Option PublicChild := do
  if 2 ^ 31 ≤ i then none else
  let I := hmacSha512 parent.chain (parent.point ++ bigEndian 4 i)
  let point ← Secp256k1.tweakPublic parent.point (ofBigEndian (I.take 32))
  some ⟨point, I.drop 32⟩

/-- The origin describes the serialized depth and the last child number, or the root metadata. -/
def MatchesOrigin (path : List Nat) (key : ExtendedPublicKey) : Prop :=
  key.depth = path.length ∧ key.child = path.getLastD 0 ∧
    (path.isEmpty → key.parent = [0, 0, 0, 0])

structure Signer where
  fingerprint : List UInt8
  path : List Nat
  key : ExtendedPublicKey
  deriving DecidableEq

structure Wallet where
  required : Nat
  signers : List Signer
  deriving DecidableEq

/-- BIP-388 requires the keys to be pairwise distinct. The point identifies the public key. -/
def Wallet.ValidList (wallet : Wallet) : Prop :=
  2 ≤ wallet.required ∧ wallet.required ≤ wallet.signers.length ∧ wallet.signers.length ≤ 5 ∧
    (wallet.signers.map (·.key.point)).Nodup ∧
    ∀ signer ∈ wallet.signers, MatchesOrigin signer.path signer.key

private def decimal (digits : List UInt8) : Option Nat := do
  if digits.isEmpty then none else
  let values ← digits.mapM fun b => if 48 ≤ b.toNat ∧ b.toNat ≤ 57 then some (b.toNat - 48) else none
  let n := values.foldl (fun n d => 10 * n + d) 0
  if n < 2 ^ 31 then some n else none

private def pathStep (part : List UInt8) : Option Nat :=
  match part.reverse with
  | mark :: rest =>
    if mark = 0x68 ∨ mark = 0x27 then (decimal rest.reverse).map (· + 2 ^ 31)
    else decimal part
  | [] => none

private def fingerprint (digits : List UInt8) : Option (List UInt8) := do
  if digits.length ≠ 8 then none else
  let values ← digits.mapM fun b =>
    let alphabet := ascii "0123456789abcdefABCDEF"
    (alphabet.idxOf? b).map fun d => if d < 16 then d else d - 6
  (pieces 2 values).mapM fun row => do
    let a ← row[0]?
    let b ← row[1]?
    some (UInt8.ofNat (16 * a + b))

private def parseSigner (text : List UInt8) : Option Signer := do
  let pieces := text.splitOn 0x5d
  let [head, tail] := pieces | none
  if head.head? ≠ some 0x5b ∨ tail.drop 111 ≠ ascii "/<0;1>/*" then none else
  let origin := (head.drop 1).splitOn 0x2f
  let f ← fingerprint (origin.headD [])
  let path ← (origin.drop 1).mapM pathStep
  let key ← tpub (tail.take 111)
  if key.depth ≠ path.length ∨ key.child ≠ path.getLastD 0 ∨
      (path.isEmpty ∧ key.parent ≠ [0, 0, 0, 0]) ∨ (Secp256k1.decompress key.point).isNone then none
  else some ⟨f, path, key⟩

/-- A checksummed BIP-383 `wsh(sortedmulti(...))` body with BIP-389's two branches and wildcard. -/
def read (text : List UInt8) : Option Wallet := do
  if text.length < 9 then none else
  let body := text.take (text.length - 9)
  let check ← checksum body
  if text.drop body.length ≠ 0x23 :: check then none else
  let opening := ascii "wsh(sortedmulti("
  let tail := body.drop opening.length
  if body.take opening.length ≠ opening ∨ tail.reverse.take 2 ≠ ascii "))" then none else
  let parts := (tail.take (tail.length - 2)).splitOn 0x2c
  let required ← decimal (parts.headD [])
  let signers ← (parts.drop 1).mapM parseSigner
  if 2 ≤ required ∧ required ≤ signers.length ∧ signers.length ≤ 5 ∧
      (signers.map (·.key.point)).Nodup then some ⟨required, signers⟩ else none

/-- The descriptor denotes its single decoded list and threshold. -/
def Encodes (text : List UInt8) (wallet : Wallet) : Prop := read text = some wallet

private theorem parse_signer_valid {text : List UInt8} {signer : Signer}
    (parsed : parseSigner text = some signer) :
    MatchesOrigin signer.path signer.key ∧ ∃ point, Secp256k1.decompress signer.key.point = some point := by
  unfold parseSigner at parsed
  dsimp only at parsed
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨ fp, _, path, _, key, _, parsed ⟩ := parsed
  split at parsed
  · contradiction
  · rename_i accepted
    obtain rfl := Option.some.inj parsed
    simp only [not_or, not_not] at accepted
    constructor
    · refine ⟨accepted.1, accepted.2.1, ?_⟩
      intro none
      by_contra parent
      exact accepted.2.2.1 ⟨none, parent⟩
    · cases point : Secp256k1.decompress key.point
      · simp [point] at accepted
      · exact ⟨_, rfl⟩

private theorem parsed_signers_valid {parts : List (List UInt8)} {signers : List Signer}
    (parsed : parts.mapM parseSigner = some signers) :
    ∀ signer ∈ signers, MatchesOrigin signer.path signer.key ∧
      ∃ point, Secp256k1.decompress signer.key.point = some point := by
  induction parts generalizing signers with
  | nil =>
    simp_all
  | cons part rest ih =>
    rw [List.mapM_cons] at parsed
    cases parseFirst : parseSigner part with
    | none => simp [parseFirst] at parsed
    | some first =>
      cases parseTail : rest.mapM parseSigner with
      | none => simp [parseFirst, parseTail] at parsed
      | some tail =>
        rw [parseFirst, parseTail] at parsed
        change some (first :: tail) = some signers at parsed
        obtain rfl := Option.some.inj parsed
        intro signer mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact parse_signer_valid parseFirst
        · exact ih parseTail signer later

/-- Every list decoded by the descriptor grammar has the stated bounds and matching origins. -/
theorem read_valid {text : List UInt8} {wallet : Wallet} (parsed : read text = some wallet) :
    wallet.ValidList ∧ ∀ signer ∈ wallet.signers, ∃ point, Secp256k1.decompress signer.key.point = some point := by
  unfold read at parsed
  split at parsed <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at parsed
  obtain ⟨check, _, parsed⟩ := parsed
  split at parsed <;> try contradiction
  split at parsed <;> try contradiction
  simp only [Option.bind_eq_some_iff] at parsed
  obtain ⟨required, _, signers, decoded, parsed⟩ := parsed
  split at parsed
  · rename_i limits
    obtain rfl := Option.some.inj parsed
    have every := parsed_signers_valid decoded
    exact ⟨⟨limits.1, limits.2.1, limits.2.2.1, limits.2.2.2, fun s h => (every s h).1⟩,
      fun s h => (every s h).2⟩
  · contradiction

theorem meaning_unique {text : List UInt8} {a b : Wallet}
    (ha : Encodes text a) (hb : Encodes text b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

/-- The BIP-48 origin for native SegWit shared wallets on test networks. -/
def accountPath (account : Nat) : List Nat :=
  [2 ^ 31 + 48, 2 ^ 31 + 1, 2 ^ 31 + account, 2 ^ 31 + 2]

/-- Exactly one signer has the master fingerprint, and its extended key matches the
specified private derivation at its origin. A fingerprint alone carries no authority. -/
def OwnSigner (master : Bip32.PrivateKey) (wallet : Wallet) (own account : Nat) : Prop :=
  account < 2 ^ 31 ∧
  ∃ signer root derived,
    wallet.signers[own]? = some signer ∧ signer.path = accountPath account ∧
    Secp256k1.publicKey master.k = some root ∧ signer.fingerprint = Bip32.fingerprint root ∧
    (∀ i other, wallet.signers[i]? = some other → other.fingerprint = signer.fingerprint → i = own) ∧
    Bip32.derive master signer.path = some derived ∧
    Secp256k1.publicKey derived.k = some signer.key.point ∧ derived.c = signer.key.chain

/-- BIP-389 expands the two branches in order, and BIP-32 derives the indexed child. -/
def childAt (key : ExtendedPublicKey) (change : Bool) (index : Nat) : Option PublicChild := do
  let branch ← ckdPub ⟨key.point, key.chain⟩ (if change then 1 else 0)
  ckdPub branch index

/-- BIP-67 sorts the compressed public keys by their byte encoding, after public derivation.
BIP-383 uses a direct push of every key and OP_CHECKMULTISIG. -/
def sortedScript (required : Nat) (keys : List (List UInt8)) : List UInt8 :=
  let sorted := keys.mergeSort (fun a b => decide (ofBigEndian a ≤ ofBigEndian b))
  UInt8.ofNat (0x50 + required) ::
    sorted.flatMap (fun key => 0x21 :: key) ++ [UInt8.ofNat (0x50 + keys.length), 0xae]

def witnessScript (wallet : Wallet) (change : Bool) (index : Nat) : Option (List UInt8) := do
  let children ← wallet.signers.mapM fun signer => childAt signer.key change index
  let keys := children.map (·.point)
  if keys.Nodup then some (sortedScript wallet.required keys) else none

/-- BIP-141 P2WSH commits to the entire witness script. -/
def program (script : List UInt8) : List UInt8 := [0, 32] ++ sha256 script

structure Witness where
  path : Spec.KeyPath
  point : List UInt8
  script : List UInt8

/-- BIP-174 derivation for the one device. The other fingerprints carry no claim. -/
def Matches (wallet : Wallet) (own account : Nat) (signer : Signer) (m : Map) (kind : Nat)
    (scriptPubkey : List UInt8) (witness : Witness) : Prop :=
  witness.path.account = account ∧ witness.path.taproot = false ∧
  wallet.signers[own]? = some signer ∧
  (childAt signer.key witness.path.change witness.path.index).map (·.point) = some witness.point ∧
  witnessScript wallet witness.path.change witness.path.index = some witness.script ∧
  scriptPubkey = program witness.script ∧
  claimsFor signer.fingerprint kind m =
    [⟨false, witness.point, signer.fingerprint ++
      (accountPath account ++ [if witness.path.change then 1 else 0, witness.path.index]).flatMap
        (littleEndian 4)⟩]

/-- Every input requires its full previous transaction and the witness script. The other
partial signatures in the map have no bearing on the review. -/
def SpendsShared (wallet : Wallet) (own account : Nat) (signer : Signer)
    (m : Map) (input : Input) (spent : Output) (witness : Witness) : Prop :=
  Funding m input spent ∧ (∃ bytes, m.Has inNonWitnessUtxo (some bytes)) ∧
  (m.Has inSighashType none ∨ m.Has inSighashType (some (littleEndian 4 sighashAll))) ∧
  m.Has 0x05 (some witness.script) ∧
  Matches wallet own account signer m inBip32Derivation spent.script witness

def DestinationOf (wallet : Wallet) (own account : Nat) (signer : Signer) (used : List Spec.KeyPath)
    (m : Map) (output : Output) : Destination → Prop
  | .change path => ∃ w, Matches wallet own account signer m outBip32Derivation output.script w ∧
      (m.Has 0x01 none ∨ m.Has 0x01 (some w.script)) ∧ w.path = path ∧ MayBeChange used path
  | .own path address => ∃ w, Matches wallet own account signer m outBip32Derivation output.script w ∧
      (m.Has 0x01 none ∨ m.Has 0x01 (some w.script)) ∧ w.path = path ∧
      ¬ MayBeChange used path ∧ IsAddress output.script address
  | .address address => claimsFor signer.fingerprint outBip32Derivation m = [] ∧
      IsAddress output.script address
  | .data bytes => claimsFor signer.fingerprint outBip32Derivation m = [] ∧
      output.script = 0x6a :: bytes

structure Payment (wallet : Wallet) (own account : Nat) (signer : Signer) (bytes : List UInt8)
    (psbt : Psbt) (tx : Transaction) (inputs : List (Output × Witness))
    (destinations : List Destination) : Prop where
  file : EncodesPsbt bytes psbt tx
  small : psbt.Small
  signatureRoom : ∀ m ∈ psbt.inputs, m.length < maxFields
  outputs : tx.outputs ≠ []
  distinctInputs : (tx.inputs.map fun i => (i.txid, i.vout)).Nodup
  heightOnly : tx.effectiveLock < 500000000
  noTimeDelay : ∀ i ∈ tx.inputs, i.NoTimeDelay
  spends : List.Forall₂ (fun (m, i) (o, w) => SpendsShared wallet own account signer m i o w)
    (psbt.inputs.zip tx.inputs) inputs
  goesTo : List.Forall₂
    (fun (m, o) d => DestinationOf wallet own account signer (inputs.map (·.2.path)) m o d)
    (psbt.outputs.zip tx.outputs) destinations
  possible : total (inputs.map (·.1)) ≤ maxMoney
  covered : total tx.outputs ≤ total (inputs.map (·.1))

/-- BIP-143 ALL encodes the entire witness script as the script code of a shared input. -/
def signedDigest (tx : Transaction) (input : Input) (spent : Output × Witness) : List UInt8 :=
  tx.witnessDigest input spent.2.script spent.1.amount

/-- BIP-174 appends one checked partial signature per input and preserves the other fields. -/
def SignedPayment (p : Psbt) (inputs : List (Output × Witness)) (raw : List (List UInt8))
    (signed : Psbt) : Prop :=
  raw.length = p.inputs.length ∧ inputs.length = p.inputs.length ∧
  signed = p.addToInputs (List.zipWith (fun (_, w) sig => partialSig w.point (der sig)) inputs raw)

end Spec.Shared
