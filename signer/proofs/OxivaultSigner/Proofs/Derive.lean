import OxivaultSigner.Proofs.Equal
import OxivaultSigner.Meaning.Curve
import OxivaultSigner.Proofs.Seed

/-! # Keys from a seed -/

open Aeneas Aeneas.Std Result core_rs core_rs.derive Spec
open Spec.Bip32 (master ckdPriv)
open Spec.Secp256k1 (n publicKey)
open Meaning (CurveLaws number)
open core.result.Result (Ok Err)

namespace Proofs.Derive

theorem copy_whole {α : Type} (inst : core.marker.Copy α) (s t : Slice α)
    (h : s.val.length = t.val.length) : core.slice.Slice.copy_from_slice inst s t = ok t := by
  have : s.len = t.len := UScalar.eq_of_val_eq (by simpa using h)
  simp [core.slice.Slice.copy_from_slice, this]

@[step]
theorem halves_spec (b : Array U8 64#usize) :
    halves b ⦃ left right => Meaning.bytes left.val = (Meaning.bytes b.val).take 32 ∧
      Meaning.bytes right.val = (Meaning.bytes b.val).drop 32 ⦄ := by
  unfold halves
  step as ⟨ a, back, ha, hb ⟩
  step as ⟨ s1, h1 ⟩
  have l1 : s1.val.length = 32 := by simp [h1, List.slice]
  rw [copy_whole _ _ _ (by simp [ha, l1])]
  simp only [Std.bind_ok]
  step as ⟨ a', back', ha', hb' ⟩
  step as ⟨ s2, h2 ⟩
  have l2 : s2.val.length = 32 := by simp [h2]
  rw [copy_whole _ _ _ (by simp [ha', l2])]
  simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair, hb, hb']
  rw [Array.from_slice_val _ _ (by simp [l1]), Array.from_slice_val _ _ (by simp [l2]), h1, h2]
  constructor
  · simp [Meaning.bytes, List.slice]
  · simp [Meaning.bytes]

/-- A number that fits comes back from its bytes. -/
theorem littleEndian_of (l : List UInt8) :
    littleEndian l.length (ofLittleEndian l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have := b.toNat_lt
    rw [List.length_cons, ofLittleEndian, littleEndian, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt this,
      Nat.zero_add, ih]
    simp

theorem bigEndian_of (l : List UInt8) (count : Nat) (h : l.length = count) :
    bigEndian count (ofBigEndian l) = l := by
  have := littleEndian_of l.reverse
  rw [List.length_reverse, h] at this
  rw [bigEndian, ofBigEndian, this, List.reverse_reverse]

@[step]
theorem zero_first_spec (secret : Array U8 32#usize) :
    zero_first secret ⦃ b =>
      Meaning.bytes b.val = 0x00 :: bigEndian 32 (number secret) ⦄ := by
  unfold zero_first
  step as ⟨ s, back, h1, h2, h_back ⟩
  simp only [lift, Std.bind_ok]
  rw [copy_whole _ _ _ (by scalar_tac)]
  simp only [Std.bind_ok, WP.spec_ok, h_back]
  rw [number, bigEndian_of _ _ (by simp [Meaning.bytes]), Array.repeat_val, Array.val_to_slice]
  have len : secret.val.length = 32 := by simp
  have : (List.replicate 33 0#u8).setSlice! 1 secret.val = 0#u8 :: secret.val := by
    simp [List.setSlice!, len]
  refine (congrArg Meaning.bytes this).trans ?_
  rfl

variable {C : Type} {inst : curve.Curve C} {c : C}

@[step]
theorem public_key_spec (laws : CurveLaws inst c) (secret : Array U8 32#usize) :
    derive.public_key inst c secret ⦃ answer =>
      match answer with
      | Ok key => publicKey (number secret) = some (Meaning.bytes key.val)
      | Err _ => publicKey (number secret) = none ⦄ := by
  unfold derive.public_key
  step with laws.public_key secret as ⟨ o, h ⟩
  rcases o with - | key
  · simpa using h.symm
  · simpa using h.symm

theorem has_public_key {k : Nat} {key : List UInt8} (h : publicKey k = some key) :
    1 ≤ k ∧ k < n := by
  unfold publicKey at h
  split at h
  · assumption
  · simp at h

/-- A private key that BIP-32 allows. -/
def Valid (key : derive.PrivateKey) : Prop := 1 ≤ number key.secret ∧ number key.secret < n

@[step]
theorem master_spec (laws : CurveLaws inst c) (seed : Slice U8) :
    derive.PrivateKey.master inst c seed ⦃ answer =>
      match answer with
      | Ok key => Valid key ∧ master (Meaning.bytes seed.val) = some (Meaning.privateKey key)
      | Err _ => ∀ m, master (Meaning.bytes seed.val) = some m → publicKey m.k = none ⦄ := by
  unfold derive.PrivateKey.master
  simp only [lift, Std.bind_ok]
  step as ⟨ i, hi ⟩
  step as ⟨ left, right, h_left, h_right ⟩
  step with public_key_spec laws left as ⟨ answer, h ⟩
  have tag : Meaning.bytes [66#u8, 105#u8, 116#u8, 99#u8, 111#u8, 105#u8, 110#u8, 32#u8, 115#u8,
      101#u8, 101#u8, 100#u8] = "Bitcoin seed".toList.map fun c => UInt8.ofNat c.toNat := rfl
  have hi : Meaning.bytes i.val = hmacSha512 ("Bitcoin seed".toList.map fun c =>
      UInt8.ofNat c.toNat) (Meaning.bytes seed.val) := by
    rw [hi, ← tag]; rfl
  rw [hi] at h_left h_right
  rcases answer with key | e
  · question_mark
    have valid := has_public_key h
    refine ⟨ valid, ?_ ⟩
    unfold Valid number at valid
    rw [h_left] at valid
    rw [master, if_neg (by omega), Meaning.privateKey, number, h_left, h_right]
  · question_mark
    intro m hm
    unfold master at hm
    dsimp only at hm
    split at hm
    · simp at hm
    · simp only [Option.some.injEq] at hm
      rw [← hm, ← h_left]; exact h

theorem be_u32 (x : U32) : Meaning.bytes (core.num.U32.to_be_bytes x).val = bigEndian 4 x.val := by
  rw [← UScalar.bv_toNat]; exact be_bytes x _ (by simp [core.num.U32.to_be_bytes])

/-- What both kinds of children do with the bytes of the parent. -/
def ckdFrom (parent : Bip32.PrivateKey) (start : List UInt8) (i : Nat) : Option Bip32.PrivateKey :=
  let I := hmacSha512 parent.c (start ++ bigEndian 4 i)
  let IL := ofBigEndian (I.take 32)
  let ki := (IL + parent.k) % n
  if n ≤ IL ∨ ki = 0 then none else some { k := ki, c := I.drop 32 }

@[step]
theorem next_spec (laws : CurveLaws inst c) (key : derive.PrivateKey) (valid : Valid key)
    (parent : Array U8 33#usize) (i : U32) :
    derive.PrivateKey.next inst key c parent i ⦃ answer =>
      match answer with
      | Ok child => Valid child ∧ ckdFrom (Meaning.privateKey key) (Meaning.bytes parent.val) i.val =
          some (Meaning.privateKey child)
      | Err _ => ckdFrom (Meaning.privateKey key) (Meaning.bytes parent.val) i.val = none ⦄ := by
  unfold derive.PrivateKey.next
  simp only [lift, Std.bind_ok]
  step as ⟨ h0, k0 ⟩
  step with hmac_update_spec h0 _ _ _ k0 as ⟨ h1, k1 ⟩
  step with hmac_update_spec h1 _ _ _ k1 as ⟨ h2, k2 ⟩
  step with hmac_finish_spec h2 _ _ k2 as ⟨ I, hI ⟩
  step as ⟨ left, right, h_left, h_right ⟩
  step with laws.add key.secret left valid.1 valid.2 as ⟨ o, ho ⟩
  simp only [Array.val_to_slice, be_u32, List.nil_append] at hI
  rw [hI] at h_left h_right
  have IL : number left = ofBigEndian ((hmacSha512 (Meaning.bytes key.chain_code.val)
    (Meaning.bytes parent.val ++ bigEndian 4 i.val)).take 32) := by rw [number, h_left]
  have positive : 0 < n := by decide
  rcases o with - | secret
  · simp only [WP.spec_ok]
    simp only [ckdFrom, Meaning.privateKey, ← IL]
    split at ho
    · rename_i bad; rw [if_pos bad]
    · simp at ho
  · simp only [WP.spec_ok]
    simp only [ckdFrom, Meaning.privateKey, ← IL]
    split at ho
    · simp at ho
    · rename_i good
      have ho : number secret = (number left + number key.secret) % n := by simpa using ho
      rw [if_neg good, ← h_right, ← ho]
      have := Nat.mod_lt (number left + number key.secret) positive
      exact ⟨ ⟨ by rw [ho]; omega, by rw [ho]; exact this ⟩, rfl ⟩

@[step]
theorem child_spec (laws : CurveLaws inst c) (key : derive.PrivateKey) (valid : Valid key)
    (i : U32) :
    derive.PrivateKey.child inst key c i ⦃ answer =>
      match answer with
      | Ok child => Valid child ∧
          ckdPriv (Meaning.privateKey key) i.val = some (Meaning.privateKey child)
      | Err _ => ckdPriv (Meaning.privateKey key) i.val = none ⦄ := by
  have from_start (start : List UInt8) (h : (if 2 ^ 31 ≤ i.val then
      some (0x00 :: bigEndian 32 (Meaning.privateKey key).k)
      else publicKey (Meaning.privateKey key).k) = some start) :
      ckdPriv (Meaning.privateKey key) i.val = ckdFrom (Meaning.privateKey key) start i.val := by
    unfold ckdPriv
    rw [h]; rfl
  unfold derive.PrivateKey.child
  simp only [HARDENED]
  split
  · rename_i large
    have large : 2 ^ 31 ≤ i.val := by simpa using large
    step as ⟨ parent, h_parent ⟩
    rw [from_start _ (if_pos large), show (Meaning.privateKey key).k = number key.secret from rfl,
      ← h_parent]
    exact next_spec laws key valid parent i
  · rename_i small
    have small : ¬ 2 ^ 31 ≤ i.val := by simpa using small
    step with public_key_spec laws key.secret as ⟨ answer, h ⟩
    rcases answer with parent | e
    · question_mark
      rw [from_start _ ((if_neg small).trans h)]
      exact next_spec laws key valid parent i
    · question_mark
      unfold ckdPriv
      rw [if_neg small, show (Meaning.privateKey key).k = number key.secret from rfl, h]
      rfl

theorem first_four {α : Type} (l : List α) (h : l.length = 20) :
    [l[0], l[1], l[2], l[3]] = l.take 4 := by
  match l, h with
  | x0 :: x1 :: x2 :: x3 :: rest, _ => rfl

@[step]
theorem fingerprint_spec (laws : CurveLaws inst c) (key : derive.PrivateKey) :
    derive.PrivateKey.fingerprint inst key c ⦃ answer =>
      match answer with
      | Ok f => ∃ K, publicKey (number key.secret) = some K ∧
          Meaning.bytes f.val = Spec.Bip32.fingerprint K
      | Err _ => publicKey (number key.secret) = none ⦄ := by
  unfold derive.PrivateKey.fingerprint derive.PrivateKey.public_key
  step with public_key_spec laws key.secret as ⟨ answer, h ⟩
  rcases answer with pk | e
  · question_mark
    simp only [lift, Std.bind_ok]
    step as ⟨ hash, h_hash ⟩
    step as ⟨ a, ha ⟩
    step as ⟨ b, hb ⟩
    step as ⟨ c, hc ⟩
    step as ⟨ d, hd ⟩
    refine ⟨ _, h, ?_ ⟩
    rw [Array.val_to_slice] at h_hash
    rw [Spec.Bip32.fingerprint, ← h_hash, Array.make_val, ha, hb, hc, hd,
      first_four hash.val (by simp), Meaning.bytes, Meaning.bytes, List.map_take]
  · question_mark
    exact h

/-! ## The wallet -/

/-- `w` is the wallet of the master key `m`. -/
structure IsMaster (w : derive.Master) (m : Bip32.PrivateKey) : Prop where
  valid : Valid w.key
  key : Meaning.privateKey w.key = m
  fingerprint : ∃ K, publicKey m.k = some K ∧
    Meaning.bytes w.fingerprint.val = Spec.Bip32.fingerprint K

@[step]
theorem from_words_spec (laws : CurveLaws inst c) (words passphrase : Slice U8) :
    derive.Master.from_words inst c words passphrase ⦃ answer =>
      match answer with
      | Ok w => Bip39.IsSentence (Meaning.bytes words.val) ∧
          Bip39.Printable (Meaning.bytes passphrase.val) ∧
          ∃ m, master (Bip39.seed (Meaning.bytes words.val) (Meaning.bytes passphrase.val)) = some m ∧
            IsMaster w m
      | Err _ => ¬ (Bip39.IsSentence (Meaning.bytes words.val) ∧
          Bip39.Printable (Meaning.bytes passphrase.val)) ∨
          ∀ m, master (Bip39.seed (Meaning.bytes words.val) (Meaning.bytes passphrase.val)) = some m →
            publicKey m.k = none ⦄ := by
  unfold derive.Master.from_words
  step with Seed.seed_from_words_spec words passphrase as ⟨ r, h ⟩
  rcases r with seed | e
  swap
  · question_mark; exact .inl h
  question_mark
  obtain ⟨ h1, h2, h_seed ⟩ := h
  simp only [lift, Std.bind_ok]
  step with master_spec laws seed.to_slice as ⟨ r, h ⟩
  rw [Array.val_to_slice, h_seed] at h
  rcases r with key | e
  swap
  · question_mark; exact .inr h
  question_mark
  obtain ⟨ valid, h_master ⟩ := h
  step with fingerprint_spec laws key as ⟨ r, h ⟩
  rcases r with f | e
  · question_mark
    exact ⟨ h1, h2, _, h_master, valid, rfl, h ⟩
  · question_mark
    right
    intro m hm
    rw [h_master] at hm
    rw [← Option.some.inj hm]; exact h

/-- Two wallets are the same exactly if their master keys are, which have a chain code too. -/
@[step]
theorem same_spec (a b : derive.Master) (m m' : Bip32.PrivateKey) (ha : IsMaster a m)
    (hb : IsMaster b m') : derive.Master.same a b ⦃ r => r = true ↔ m = m' ⦄ := by
  obtain ⟨ -, rfl, - ⟩ := ha
  obtain ⟨ -, rfl, - ⟩ := hb
  have numbers : Meaning.number a.key.secret = Meaning.number b.key.secret ↔
      Meaning.bytes a.key.secret.val = Meaning.bytes b.key.secret.val := by
    constructor
    · intro h
      have := congrArg (Spec.bigEndian 32) h
      rwa [Meaning.number, Meaning.number, bigEndian_of _ _ (by simp [Meaning.bytes]),
        bigEndian_of _ _ (by simp [Meaning.bytes])] at this
    · intro h; rw [Meaning.number, Meaning.number, h]
  unfold derive.Master.same
  step as ⟨ r, h ⟩
  split
  · rename_i equal
    step as ⟨ r1, h1 ⟩
    simp only [Meaning.privateKey, Bip32.PrivateKey.mk.injEq, numbers]
    rw [h1, ← h]; simp [equal]
  · rename_i differ
    simp only [WP.spec_ok, Meaning.privateKey, Bip32.PrivateKey.mk.injEq, numbers, ← h]
    simp [differ]

/-- The path to all accounts. -/
def coinPath (taproot : Bool) : List Nat := [hardened (if taproot then 86 else 84), hardened 1]

@[step]
theorem coin_spec (laws : CurveLaws inst c) (w : derive.Master) (m : Bip32.PrivateKey)
    (is : IsMaster w m) (taproot : Bool) :
    derive.Master.coin inst w c taproot ⦃ answer =>
      match answer with
      | Ok key => Valid key ∧ Bip32.derive m (coinPath taproot) = some (Meaning.privateKey key)
      | Err _ => Bip32.derive m (coinPath taproot) = none ⦄ := by
  obtain ⟨ valid, rfl, - ⟩ := is
  unfold derive.Master.coin
  have purpose : (if taproot then ok 86#u32 else ok 84#u32) =
      ok (if taproot then 86#u32 else 84#u32) := by cases taproot <;> rfl
  have bound : (if taproot then 86#u32 else 84#u32).val ≤ 86 := by cases taproot <;> decide
  simp only [purpose, Std.bind_ok, HARDENED]
  step as ⟨ n1, h1 ⟩
  have h1 : n1.val = hardened (if taproot then 86 else 84) := by
    rw [h1]; cases taproot <;> rfl
  step with child_spec laws w.key valid n1 as ⟨ r1, k1 ⟩
  rw [h1] at k1
  rcases r1 with key1 | e
  swap
  · question_mark
    simp [Bip32.derive, coinPath, List.foldlM, k1]
  question_mark
  obtain ⟨ v1, k1 ⟩ := k1
  step as ⟨ n2, h2 ⟩
  have h2 : n2.val = hardened 1 := by simp [h2, hardened]
  step with child_spec laws key1 v1 n2 as ⟨ r2, k2 ⟩
  rw [h2] at k2
  rcases r2 with key2 | e
  · exact ⟨ k2.1, by simp [Bip32.derive, coinPath, List.foldlM, k1, k2.2] ⟩
  · simp [Bip32.derive, coinPath, List.foldlM, k1, k2]

/-- The path of an account. -/
def accountPath (taproot : Bool) (account : Nat) : List Nat := [hardened (if taproot then 86 else 84), hardened 1, hardened account]

@[step]
theorem account_spec (laws : CurveLaws inst c) (w : derive.Master) (m : Bip32.PrivateKey)
    (is : IsMaster w m) (taproot : Bool) (account : U32) :
    derive.Master.account inst w c taproot account ⦃ answer =>
      match answer with
      | Ok key => account.val < 2 ^ 31 ∧ Valid key ∧
          Bip32.derive m (accountPath taproot account.val) = some (Meaning.privateKey key)
      | Err _ => ¬ account.val < 2 ^ 31 ∨ Bip32.derive m (accountPath taproot account.val) = none ⦄ := by
  have cut : Bip32.derive m (accountPath taproot account.val) =
      (Bip32.derive m (coinPath taproot)).bind fun k => Bip32.ckdPriv k (hardened account.val) := by
    simp only [Bip32.derive, accountPath, coinPath, List.foldlM_cons, List.foldlM_nil, bind_assoc,
      bind_pure]
    cases ckdPriv m (hardened (if taproot then 86 else 84)) <;> rfl
  unfold derive.Master.account
  simp only [HARDENED]
  split
  · rename_i large
    have large : 2 ^ 31 ≤ account.val := by simpa using large
    simp only [WP.spec_ok]; left; omega
  rename_i small
  have small : account.val < 2 ^ 31 := by simpa using small
  step with coin_spec laws w m is taproot as ⟨ r2, k2 ⟩
  rcases r2 with key2 | e
  swap
  · question_mark
    right; rw [cut, k2]; rfl
  question_mark
  obtain ⟨ v2, k2 ⟩ := k2
  step as ⟨ n3, h3 ⟩
  have h3 : n3.val = hardened account.val := by simp [h3, hardened]
  step with child_spec laws key2 v2 n3 as ⟨ r3, k3 ⟩
  rw [h3] at k3
  rcases r3 with key3 | e
  · exact ⟨ small, k3.1, by rw [cut, k2]; exact k3.2 ⟩
  · right; rw [cut, k2]; exact k3

theorem derive_append (m : Bip32.PrivateKey) (a b : List Nat) :
    Bip32.derive m (a ++ b) = (Bip32.derive m a).bind fun k => Bip32.derive k b := by
  simp [Bip32.derive, List.foldlM_append]

@[step]
theorem key_spec (laws : CurveLaws inst c) (w : derive.Master) (m : Bip32.PrivateKey)
    (is : IsMaster w m) (path : derive.KeyPath) :
    derive.Master.impl.key inst w c path ⦃ answer =>
      match answer with
      | Ok key => (Meaning.path path).Valid ∧ Valid key ∧
          Bip32.derive m (Meaning.path path).numbers = some (Meaning.privateKey key)
      | Err _ => ¬ (Meaning.path path).Valid ∨
          Bip32.derive m (Meaning.path path).numbers = none ⦄ := by
  have cut : (Meaning.path path).numbers = accountPath path.taproot path.account.val ++
      [if path.change then 1 else 0, path.index.val] := rfl
  unfold derive.Master.impl.key
  simp only [HARDENED]
  split
  · rename_i large
    have large : 2 ^ 31 ≤ path.index.val := by simpa using large
    simp only [WP.spec_ok]; left; exact fun h => absurd h.2 (Nat.not_lt.mpr large)
  rename_i small
  have small : path.index.val < 2 ^ 31 := by simpa using small
  step with account_spec laws w m is path.taproot path.account as ⟨ r0, k0 ⟩
  rw [cut, derive_append]
  rcases r0 with key0 | e
  swap
  · question_mark
    rcases k0 with k0 | k0
    · left; exact fun h => k0 h.1
    · right; rw [k0]; rfl
  question_mark
  obtain ⟨ account_small, v0, k0 ⟩ := k0
  rw [k0, Option.bind_some]
  step as ⟨ n1, h1 ⟩
  have h1 : n1.val = if path.change then 1 else 0 := by
    rw [h1]; cases path.change <;> rfl
  step with child_spec laws key0 v0 n1 as ⟨ r1, k1 ⟩
  rw [h1] at k1
  rcases r1 with key1 | e
  swap
  · question_mark
    right; simp [Bip32.derive, List.foldlM, k1]
  question_mark
  obtain ⟨ v1, k1 ⟩ := k1
  step with child_spec laws key1 v1 path.index as ⟨ r2, k2 ⟩
  rcases r2 with key2 | e
  · obtain ⟨ v2, k2 ⟩ := k2
    exact ⟨ ⟨ account_small, small ⟩, v2, by simp [Bip32.derive, List.foldlM, k1, k2] ⟩
  · right; simp [Bip32.derive, List.foldlM, k1, k2]

end Proofs.Derive
