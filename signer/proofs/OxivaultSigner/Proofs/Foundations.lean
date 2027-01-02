import OxivaultSigner.Proofs.Taproot
import OxivaultSigner.Proofs.Signed
import OxivaultSigner.Proofs.Claims
import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Proofs.WordCode
import OxivaultSigner.Proofs.Laws
import OxivaultSigner.Proofs.Signing
import OxivaultSigner.Proofs.History
import OxivaultSigner.Proofs.Splitting

/-! # Hashes, file format, addresses, words and dice -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal)
open core_rs.psbt (Psbt)
open core_rs.unsigned (UnsignedTransaction)
open core_rs.derive (KeyPath PrivateKey Master)
open core_rs.keys (WalletKey)
open core_rs.signed (Signature)
open core_rs.review (Review SigningRequest Decision Shown Destination ToSign)
open core_rs (session.Key)
open core_rs.session (Session)
open core_rs.joining (Joiner)
open core_rs.splitting (Splitter)
open core.result.Result (Ok Err)

namespace Theorems

/-- The call comes back with a value. It does not panic, overflow or run forever. -/
def Returns {α : Type} (call : Result α) : Prop := ∃ value, call = ok value

theorem of_ok {α : Type} {call : Result α} {value : α} {P : α → Prop} (h : call ⦃ P ⦄)
    (e : call = ok value) : P value := by
  rwa [e, WP.spec_ok] at h

theorem returns {α : Type} {call : Result α} {P : α → Prop} (h : call ⦃ P ⦄) : Returns call := by
  obtain ⟨ value, e, - ⟩ := Proofs.comes_back h
  exact ⟨ value, e ⟩

variable (file : Slice U8)

/-! ## H1. The hashes

Each hash function comes back, for a message of any length, with what its specification says. The
standards define a hash for messages below 2^64 bits, and no larger one fits a machine. -/

section
variable (message : Slice U8)

theorem h1_sha256 : ∃ d, core_rs.hash.sha256 message = ok d ∧
    Meaning.bytes d.val = Spec.sha256 (Meaning.bytes message.val) :=
  Proofs.comes_back (Proofs.sha256_spec message)

theorem h1_ripemd160 : ∃ d, core_rs.hash.ripemd160 message = ok d ∧
    Meaning.bytes d.val = Spec.ripemd160 (Meaning.bytes message.val) :=
  Proofs.comes_back (Proofs.ripemd160_spec message)

theorem h1_hash256 : ∃ d, core_rs.hash.hash256 message = ok d ∧
    Meaning.bytes d.val = Spec.hash256 (Meaning.bytes message.val) :=
  Proofs.comes_back (Proofs.hash256_spec message)

theorem h1_hash160 : ∃ d, core_rs.hash.hash160 message = ok d ∧
    Meaning.bytes d.val = Spec.hash160 (Meaning.bytes message.val) :=
  Proofs.comes_back (Proofs.hash160_spec message)

end

/-! ## H2. The hashes for keys

The same for the functions that make keys from words. FIPS 180-4 defines SHA-512 for messages below
2^128 bits. PBKDF2 puts `label` and `salt` together, and gives the first 64 bytes of its output. For
no iterations at all, which RFC 8018 does not allow, it gives the same as for one. -/

theorem h2_sha512 (message : Slice U8) : ∃ d, core_rs.hash.sha512 message = ok d ∧
    Meaning.bytes d.val = Spec.sha512 (Meaning.bytes message.val) :=
  Proofs.comes_back (Proofs.sha512_spec message)

theorem h2_hmac_sha512 (key message : Slice U8) :
    ∃ d, core_rs.hmac.hmac_sha512 key message = ok d ∧ Meaning.bytes d.val =
      Spec.hmacSha512 (Meaning.bytes key.val) (Meaning.bytes message.val) :=
  Proofs.comes_back (Proofs.hmac_sha512_spec key message)

theorem h2_pbkdf2 (password label salt : Slice U8) (iterations : U32) :
    ∃ d, core_rs.hmac.pbkdf2_hmac_sha512 password label salt iterations = ok d ∧
      Meaning.bytes d.val = Spec.pbkdf2 (Meaning.bytes password.val)
        (Meaning.bytes label.val ++ Meaning.bytes salt.val) iterations.val 64 :=
  Proofs.comes_back (Proofs.pbkdf2_spec password label salt iterations)

/-! ## P1. PSBT files

A file is accepted exactly if the specification writes it for some maps and some transaction, and no map
has more than 40 fields. Then the transaction that comes out is that one. -/

section
open core_rs.psbt (Psbt)
open core_rs.unsigned (UnsignedTransaction)

/-- The functions of a transaction in a file come back, and what they say is `meaning`. -/
structure Gives (r : UnsignedTransaction) (meaning : Spec.Transaction) : Prop where
  version : ∃ v, UnsignedTransaction.impl.version r = ok v ∧ v.val = meaning.version
  input_count : ∃ n, UnsignedTransaction.impl.input_count r = ok n ∧ n.val = meaning.inputs.length
  /-- The input at each position, and a refusal behind the last one. -/
  input : ∀ i : Usize, ∃ answer, UnsignedTransaction.input r i = ok answer ∧
    match answer with
    | Ok input => meaning.inputs[i.val]? = some (Meaning.input input)
    | Err _ => meaning.inputs.length ≤ i.val
  output_count : ∃ n, UnsignedTransaction.impl.output_count r = ok n ∧
    n.val = meaning.outputs.length
  output : ∀ i : Usize, ∃ answer, UnsignedTransaction.output r i = ok answer ∧
    match answer with
    | Ok output => meaning.outputs[i.val]? = some (Meaning.output output)
    | Err _ => meaning.outputs.length ≤ i.val
  lock_time : ∃ v, UnsignedTransaction.impl.lock_time r = ok v ∧ v.val = meaning.lockTime

theorem gives {r : UnsignedTransaction} {t : Spec.Transaction} (h : Proofs.Stands r t) :
    Gives r t where
  version := ⟨ _, rfl, h.version ⟩
  input_count := ⟨ _, rfl, h.input_count ⟩
  input i := Proofs.comes_back (Proofs.input_spec r i t h)
  output_count := ⟨ _, rfl, h.output_count ⟩
  output i := Proofs.comes_back (Proofs.output_spec r i t h)
  lock_time := ⟨ _, rfl, h.lock_time ⟩

theorem p1_returns : Returns (Psbt.parse file) := returns (Proofs.psbt_parse_spec file)

/-- Accepted bytes are exactly the file that the specification writes for the result. -/
theorem p1_exact (r : Psbt) (accepted : Psbt.parse file = ok (Ok r)) :
    ∃ p t, Spec.EncodesPsbt (Meaning.bytes file.val) p t ∧ p.Small ∧
      ∃ tx, Psbt.impl.transaction r = ok tx ∧ Gives tx t := by
  obtain ⟨ p, t, h, e ⟩ := of_ok (Proofs.psbt_parse_spec file) accepted
  exact ⟨ p, t, ⟨ h.valid, e ⟩, h.small, _, rfl, gives h.transaction ⟩

/-- Every file that the specification allows is accepted, if it is within the signer's own limit. -/
theorem p1_complete (p : Spec.Psbt) (t : Spec.Transaction)
    (written : Spec.EncodesPsbt (Meaning.bytes file.val) p t) (small : p.Small) :
    ∃ r, Psbt.parse file = ok (Ok r) := by
  obtain ⟨ r, e, h ⟩ := Proofs.comes_back (Proofs.psbt_parse_spec file)
  rcases r with r | refusal
  · exact ⟨ r, e ⟩
  · exact absurd written.2 (h p t written.1 small)

/-- T2. A file has one meaning: no other maps and no other transaction are written as the same bytes. -/
theorem p1_one_meaning (written : List UInt8) (p p' : Spec.Psbt) (t t' : Spec.Transaction)
    (h : Spec.EncodesPsbt written p t) (h' : Spec.EncodesPsbt written p' t') : p = p' ∧ t = t' :=
  Proofs.psbt_unique h h'

/-! ## A1. The text of an address -/

/-- A script gets the text that the standards give it, and is refused if they give it none. -/
theorem a1_address (script : Slice U8) :
    ∃ answer, core_rs.address.address script = ok answer ∧
      match answer with
      | Ok text => ∃ shown, core_rs.address.Text.as_bytes text = ok shown ∧
          Spec.IsAddress (Meaning.bytes script.val) (Meaning.bytes shown.val)
      | Err _ => ∀ text, ¬ Spec.IsAddress (Meaning.bytes script.val) text := by
  obtain ⟨ answer, e, h ⟩ := Proofs.comes_back (Proofs.address_spec script)
  refine ⟨ answer, e, ?_ ⟩
  rcases answer with text | refusal
  · obtain ⟨ _, h, holds ⟩ := h
    obtain ⟨ shown, e, rfl ⟩ := Proofs.comes_back (Proofs.as_bytes_spec text _ holds)
    exact ⟨ shown, e, h ⟩
  · exact h

/-- The standards give a script at most one address. -/
theorem a1_one_address (script text text' : List UInt8) (h : Spec.IsAddress script text)
    (h' : Spec.IsAddress script text') : text = text' :=
  Proofs.address_unique h h'

/-! ## R1. Receiving addresses -/

/-- The result is the address of the test-network key at the requested external path.
If derivation or encoding fails, including for a hardened account or index, no text is returned. -/
theorem r1_receiving_address {C : Type} {inst : core_rs.curve.Curve C} {curve : C}
    (laws : Meaning.CurveLaws inst curve) (wallet : Master) (master : Spec.Bip32.PrivateKey)
    (is : Proofs.Derive.IsMaster wallet master) (taproot : Bool) (account index : U32) :
    ∃ answer, core_rs.claims.receiving_address inst curve wallet taproot account index = ok answer ∧
      match answer with
      | Ok t => ∃ text, Meaning.Reads t text ∧ Spec.ReceivesAt master taproot account.val index.val text
      | Err _ => ∀ text, ¬ Spec.ReceivesAt master taproot account.val index.val text := by
  obtain ⟨answer, e, h⟩ :=
    Proofs.comes_back (Proofs.Claims.receiving_address_spec laws wallet master is taproot account index)
  refine ⟨answer, e, ?_⟩
  rcases answer with t | e
  · obtain ⟨text, holds, receives⟩ := h
    exact ⟨text, Proofs.comes_back (Proofs.as_bytes_spec t text holds), receives⟩
  · exact h

/-! ## K1. From words to a seed -/

/-- The words are accepted exactly if BIP-39 allows them, and the passphrase exactly if it is in
printable ASCII. The seed is then the one of BIP-39. A refusal is an answer, not a crash. -/
theorem k1_seed (words passphrase : Slice U8) :
    ∃ answer, core_rs.words.seed_from_words words passphrase = ok answer ∧
      match answer with
      | Ok seed => Spec.Bip39.IsSentence (Meaning.bytes words.val) ∧
          Spec.Bip39.Printable (Meaning.bytes passphrase.val) ∧ Meaning.bytes seed.val =
            Spec.Bip39.seed (Meaning.bytes words.val) (Meaning.bytes passphrase.val)
      | Err _ => ¬ (Spec.Bip39.IsSentence (Meaning.bytes words.val) ∧
          Spec.Bip39.Printable (Meaning.bytes passphrase.val)) :=
  Proofs.comes_back (Proofs.Seed.seed_from_words_spec words passphrase)

/-! ## Dice D1–D3. The BIP-39 sentence of ordered ASCII throws -/

/-- Every input returns, with the specified reason for refusal or exactly the BIP-39 sentence of
the first 16 or 32 bytes of the SHA-256 digest. -/
theorem dice_d1_words (rolls : Slice U8) (length : core_rs.dice.DiceLength)
    (space : Array U64 24#usize) :
    ∃ result, core_rs.dice.words_from_dice rolls length space = ok result ∧
      Proofs.Dice.answer length result =
        Spec.Dice.fromThrows (Proofs.Dice.size length) (Meaning.bytes rolls.val) :=
by
  obtain ⟨ result, e, h ⟩ := Proofs.comes_back (Proofs.Dice.words_spec rolls length space)
  exact ⟨ result, e, h.1 ⟩

/-- Every generated sentence, entered with a printable passphrase, gives its BIP-39 seed. -/
theorem dice_d2_seed (rolls words passphrase : Slice U8) (length : core_rs.dice.DiceLength)
    (space : Array U64 24#usize) (result)
    (generated : core_rs.dice.words_from_dice rolls length space = ok result)
    (typed : Proofs.Dice.answer length result = .ok (Meaning.bytes words.val))
    (printable : Spec.Bip39.Printable (Meaning.bytes passphrase.val)) :
    ∃ seed, core_rs.words.seed_from_words words passphrase = ok (Ok seed) ∧
      Meaning.bytes seed.val = Spec.Bip39.seed (Meaning.bytes words.val) (Meaning.bytes passphrase.val) := by
  have exact_words := (of_ok (Proofs.Dice.words_spec rolls length space) generated).1
  rw [typed, Spec.Dice.fromThrows] at exact_words
  split at exact_words
  · contradiction
  · have is : Spec.Bip39.IsSentence (Meaning.bytes words.val) := by
      refine ⟨ Spec.Dice.entropy (Proofs.Dice.size length) (Meaning.bytes rolls.val), ?_,
        Except.ok.inj exact_words ⟩
      cases length <;> simp [Spec.Dice.entropy, Proofs.Dice.size, Spec.Dice.Length.entropyBytes]
    obtain ⟨ answer, eq, valid ⟩ := k1_seed words passphrase
    cases answer with
    | Ok seed => exact ⟨ seed, eq, valid.2.2 ⟩
    | Err e => exact (valid ⟨ is, printable ⟩).elim

/-- The dice check has exactly its specified two tests. With enough valid throws in the allowed
range, their only effect is to refuse the list. -/
theorem dice_d3_quality (rolls : Slice U8) (length : core_rs.dice.DiceLength)
    (least : (Proofs.Dice.size length).minimum ≤ rolls.val.length)
    (limit : rolls.val.length ≤ Spec.Dice.limit)
    (digits : (Meaning.bytes rolls.val).all Spec.Dice.isThrow = true) :
    ∃ bad, core_rs.dice.bad_dice rolls length = ok bad ∧
      bad = Spec.Dice.badDice (Proofs.Dice.size length) (Meaning.bytes rolls.val) ∧
      Spec.Dice.fromThrows (Proofs.Dice.size length) (Meaning.bytes rolls.val) =
        if bad then .error .badDice
        else .ok (Spec.Bip39.sentence
          (Spec.Dice.entropy (Proofs.Dice.size length) (Meaning.bytes rolls.val))) := by
  obtain ⟨ bad, result, exact_check ⟩ :=
    Proofs.comes_back (Proofs.Dice.bad_dice_spec rolls length limit)
  refine ⟨ bad, result, exact_check, ?_ ⟩
  cases bad <;> simp [Spec.Dice.fromThrows, Spec.Dice.check, Proofs.bytes_length,
    Nat.not_lt_of_ge least, Nat.not_lt_of_ge limit, digits, ← exact_check]

/-! ## Q1, Q2. Seed words in a QR code -/

/-- Q1. The data of a code is accepted exactly if the SeedQR specification writes it for 16 or 32 bytes of
entropy. The words are then the BIP-39 sentence of that entropy, in its order. -/
theorem q1_read (code : Slice U8) (space : Array U64 24#usize) :
    ∃ answer words, core_rs.word_code.words_from_code code space = ok (answer, words) ∧
      match answer with
      | Ok count => ∃ entropy, Spec.SeedQr.IsCode (Meaning.bytes code.val) entropy ∧
          Meaning.diceSentence count.val words.val = Spec.Bip39.sentence entropy
      | Err _ => ¬ ∃ entropy, Spec.SeedQr.IsCode (Meaning.bytes code.val) entropy := by
  obtain ⟨ ⟨ answer, words ⟩, e, h ⟩ := Proofs.comes_back (Proofs.WordCode.words_from_code_spec code space)
  refine ⟨ answer, words, e, ?_ ⟩
  rcases answer with count | err
  · obtain ⟨ entropy, is, len, room, spells ⟩ := h
    exact ⟨ entropy, is, by rw [len]; exact Proofs.Dice.unpack_words (by omega) spells ⟩
  · exact h

/-- A code has one meaning, so the entropy of Q1 is the only one. -/
theorem q1_one_meaning (code entropy entropy' : List UInt8) (h : Spec.SeedQr.IsCode code entropy)
    (h' : Spec.SeedQr.IsCode code entropy') : entropy = entropy' :=
  Proofs.WordCode.one_entropy h h'

/-- Q2. The code that is drawn for new words from dice is the Standard SeedQR of their entropy, and who reads
it gets the same words again. -/
theorem q2_drawn (rolls : Slice U8) (length : core_rs.dice.DiceLength) (space words : Array U64 24#usize)
    (made : core_rs.dice.words_from_dice rolls length space = ok (Ok (), words)) (used : Slice U64)
    (is_used : used.val = words.val.take (Proofs.Dice.wordCount length)) (page : Array U8 96#usize) :
    ∃ n drawn, core_rs.word_code.code_from_words used page = ok (Ok n, drawn) ∧
      (Meaning.bytes drawn.val).take n.val =
        Spec.SeedQr.standard (Spec.Dice.entropy (Proofs.Dice.size length) (Meaning.bytes rolls.val)) ∧
      ∀ (code : Slice U8) (space' : Array U64 24#usize),
        Meaning.bytes code.val = (Meaning.bytes drawn.val).take n.val →
        ∃ count, core_rs.word_code.words_from_code code space' = ok (Ok count, words) ∧
          count.val = Proofs.Dice.wordCount length := by
  obtain ⟨ spells, len ⟩ := (of_ok (Proofs.Dice.words_spec rolls length space) made).2 rfl
  have sizes : (Spec.Dice.entropy (Proofs.Dice.size length) (Meaning.bytes rolls.val)).length = 16 ∨
      (Spec.Dice.entropy (Proofs.Dice.size length) (Meaning.bytes rolls.val)).length = 32 := by
    cases length <;> simp [Spec.Dice.entropy, Proofs.Dice.size, Spec.Dice.Length.entropyBytes]
  have room : Proofs.Dice.wordCount length ≤ 24 := by cases length <;> simp [Proofs.Dice.wordCount]
  generalize Spec.Dice.entropy (Proofs.Dice.size length) (Meaning.bytes rolls.val) = entropy at *
  have packs := Proofs.WordCode.packs_of spells (by rw [len]; exact room)
  rw [len, ← is_used] at packs
  have few : used.val.length ≤ 24 := by rw [is_used]; simp
  obtain ⟨ ⟨ answer, drawn ⟩, e, h ⟩ :=
    Proofs.comes_back (Proofs.WordCode.code_from_words_spec used page)
  rcases answer with n | err
  swap
  · exact (h few _ packs).elim
  obtain ⟨ ns, packs', -, text ⟩ := h
  rw [Proofs.WordCode.packs_inj packs' packs] at text
  refine ⟨ n, drawn, e, text, ?_ ⟩
  intro code space' same
  have is : Spec.SeedQr.IsCode (Meaning.bytes code.val) entropy := ⟨ sizes, .inl (same.trans text) ⟩
  obtain ⟨ ⟨ answer, words' ⟩, e', h ⟩ :=
    Proofs.comes_back (Proofs.WordCode.words_from_code_spec code space')
  rcases answer with count | err
  swap
  · exact (h ⟨ _, is ⟩).elim
  obtain ⟨ entropy', is', count_is, -, spells' ⟩ := h
  obtain rfl := Proofs.WordCode.one_entropy is is'
  refine ⟨ count, ?_, by rw [count_is, len] ⟩
  rw [e', Proofs.WordCode.spells_inj spells' spells]

end

end Theorems
