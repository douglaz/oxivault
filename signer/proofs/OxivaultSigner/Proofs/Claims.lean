import OxivaultSigner.Proofs.Taproot
import OxivaultSigner.Generated.Claims
import OxivaultSigner.Generated.Review
import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Proofs.Review

/-!
# The keys that a file is about

The Rust code derives one key for each claim. For this file, the list of them says the same as the
wallet of the master key: `SameOwner`.
-/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open Spec.Secp256k1 (publicKey)
open Meaning (CurveLaws)

namespace Proofs.Claims

open Spec

/-- The maps of a file with the type that claims have in them, the inputs first. -/
def rows (p : Psbt) : List (Map × Nat) :=
  p.inputs.map (·, inBip32Derivation) ++ p.outputs.map (·, outBip32Derivation)

/-- For the maps of this file, both wallets own the same. -/
def SameOwner (a b : Wallet) (p : Psbt) : Prop :=
  ∀ row ∈ rows p, ∀ script key, a.Owner row.1 row.2 script key ↔ b.Owner row.1 row.2 script key

/-- What the map says is claimed for the wallet with this fingerprint: one key, at this path. -/
def Claims (fingerprint : List UInt8) (row : Map × Nat) (path : KeyPath) : Prop :=
  path.Valid ∧ ∃ key, claimsIn fingerprint row.2 row.1 =
    [⟨path.taproot, key, derivation fingerprint path⟩]

@[step]
theorem path_at_spec (file : core_rs.psbt.Psbt) (i : Usize) (fingerprint : Array U8 4#usize)
    (p : Psbt) (t : Spec.Transaction) (h : IsFile file p t) (row : Map × Nat)
    (at_i : (rows p)[i.val]? = some row) :
    core_rs.claims.path_at file i fingerprint ⦃ r =>
      match r with
      | Ok none => claimsIn (Meaning.bytes fingerprint.val) row.2 row.1 = []
      | Ok (some path) => Claims (Meaning.bytes fingerprint.val) row (Meaning.path path)
      | Err _ => claimsIn (Meaning.bytes fingerprint.val) row.2 row.1 ≠ [] ∧
          ∀ path, ¬ Claims (Meaning.bytes fingerprint.val) row path ⦄ := by
  have count := h.transaction.input_count
  have maps := h.valid.inputMaps
  have t_in : core_rs.keys.INPUT_KEY.val = inBip32Derivation := by
    simp [core_rs.keys.INPUT_KEY, inBip32Derivation]
  have t_out : core_rs.keys.OUTPUT_KEY.val = outBip32Derivation := by
    simp [core_rs.keys.OUTPUT_KEY, outBip32Derivation]
  -- What `claimed_path` says about a map is what is to show.
  have done : ∀ (kind : U64) (map : Slice U8) (m : Map) (tail : List UInt8),
      kind.val = row.2 → m = row.1 → m.Fits → Meaning.bytes map.val = m.bytes ++ tail →
      core_rs.keys.claimed_path map kind fingerprint ⦃ r =>
      match r with
      | Ok none => claimsIn (Meaning.bytes fingerprint.val) row.2 row.1 = []
      | Ok (some path) => Claims (Meaning.bytes fingerprint.val) row (Meaning.path path)
      | Err _ => claimsIn (Meaning.bytes fingerprint.val) row.2 row.1 ≠ [] ∧
          ∀ path, ¬ Claims (Meaning.bytes fingerprint.val) row path ⦄ := by
    rintro kind map m tail hk rfl fits bytes
    apply WP.spec_mono (claimed_path_spec map kind fingerprint row.1 tail fits bytes)
    rw [hk]
    rintro ((_ | path) | e) h
    · exact h
    · exact h
    · exact ⟨ h.1, fun path c => by obtain ⟨ v, key, c ⟩ := c; exact h.2 path key v c ⟩
  unfold core_rs.claims.path_at
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.input_count]
  split
  · rename_i lt
    have lt : i.val < p.inputs.length := by scalar_tac
    step with input_map_spec file i p t h as ⟨ r, h1 ⟩
    rcases r with map | e
    swap
    · omega
    question_mark
    obtain ⟨ m, tail, hm, fits, bytes ⟩ := h1
    have : row = (m, inBip32Derivation) := by
      rw [rows, List.getElem?_append_left (by simpa using lt), List.getElem?_map, hm] at at_i
      exact (Option.some.inj at_i).symm
    exact done _ map m tail (by rw [this, t_in]) (by rw [this]) fits bytes
  · rename_i ge
    have ge : p.inputs.length ≤ i.val := by scalar_tac
    step as ⟨ j, hj ⟩
    rw [rows, List.getElem?_append_right (by simpa using ge), List.length_map,
      List.getElem?_map] at at_i
    have same : j.val = i.val - p.inputs.length := by scalar_tac
    rw [← same] at at_i
    step with output_map_spec file j p t h as ⟨ r, h1 ⟩
    rcases r with map | e
    swap
    · rw [List.getElem?_eq_none h1] at at_i; simp at at_i
    question_mark
    obtain ⟨ m, tail, hm, fits, bytes ⟩ := h1
    have : row = (m, outBip32Derivation) := by
      rw [hm] at at_i
      exact (Option.some.inj at_i).symm
    exact done _ map m tail (by rw [this, t_out]) (by rw [this]) fits bytes

variable {C : Type} {inst : core_rs.curve.Curve C} {c : C}

theorem derive_one_valid_spec (laws : CurveLaws inst c) (w : core_rs.derive.Master)
    (m : Bip32.PrivateKey) (is : Derive.IsMaster w m) (path : core_rs.derive.KeyPath) :
    core_rs.claims.derive_one inst c w path ⦃ r =>
      match r with
      | Ok key => key.path = path ∧ (walletOf m).HasKey (Meaning.key key) ∧ (Meaning.path path).Valid
      | Err _ => (Meaning.path path).Valid →
          ∀ K S, ¬ (walletOf m).HasKey { path := Meaning.path path, publicKey := K, script := S } ⦄ := by
  unfold core_rs.claims.derive_one
  step with Derive.key_spec laws w m is path as ⟨ r, h ⟩
  rcases r with key | e
  swap
  · question_mark
    rintro v K S ⟨ k, P, hk, - ⟩
    rcases h with h | h
    · exact h v
    · rw [show Bip32.derive m (Meaning.path path).numbers = some k from hk] at h; simp at h
  question_mark
  obtain ⟨ valid, -, hk ⟩ := h
  unfold core_rs.derive.PrivateKey.public_key
  step with Derive.public_key_spec laws key.secret as ⟨ r, h ⟩
  rcases r with K | e
  swap
  · question_mark
    rintro - _ _ ⟨ k, P, hk', e, - ⟩
    rw [show Bip32.derive m (Meaning.path path).numbers = some k from hk'] at hk
    rw [Option.some.inj hk] at e
    rw [show publicKey (Meaning.privateKey key).k = none from h] at e
    simp at e
  question_mark
  split
  · rename_i tap
    step with Taproot.script_spec laws key.secret as ⟨ script, hs ⟩
    rcases script with _ | script
    · simp only [WP.spec_ok]
      rintro - _ _ ⟨ k, P, hk', -, -, eq ⟩
      rw [show Bip32.derive m (Meaning.path path).numbers = some k from hk'] at hk
      have none : Spec.Taproot.script (Meaning.privateKey key).k = none := hs.symm
      simp [spendingScript, Meaning.path, tap, Option.some.inj hk, none] at eq
    · simp only [WP.spec_ok]
      refine ⟨trivial, ⟨_, _, hk, h, rfl, ?_⟩, valid⟩
      simp [spendingScript, Meaning.key, Meaning.path, tap, Meaning.privateKey, ← hs]
  · rename_i legacy
    simp only [WP.spec_ok]
    refine ⟨trivial, ⟨_, _, hk, h, rfl, ?_⟩, valid⟩
    simp [spendingScript, Meaning.key, Meaning.path, legacy]

@[step]
theorem derive_one_spec (laws : CurveLaws inst c) (w : core_rs.derive.Master)
    (m : Bip32.PrivateKey) (is : Derive.IsMaster w m) (path : core_rs.derive.KeyPath) :
    core_rs.claims.derive_one inst c w path ⦃ r =>
      match r with
      | Ok key => key.path = path ∧ (walletOf m).HasKey (Meaning.key key)
      | Err _ => (Meaning.path path).Valid →
          ∀ K S, ¬ (walletOf m).HasKey { path := Meaning.path path, publicKey := K, script := S } ⦄ := by
  apply WP.spec_mono (derive_one_valid_spec laws w m is path)
  rintro (key | e) h
  · exact ⟨h.1, h.2.1⟩
  · exact h

theorem receiving_address_spec (laws : CurveLaws inst c) (w : core_rs.derive.Master)
    (m : Bip32.PrivateKey) (is : Derive.IsMaster w m) (taproot : Bool) (account index : U32) :
    core_rs.claims.receiving_address inst c w taproot account index ⦃ r =>
      match r with
      | Ok t => ∃ text, Holds t text ∧ ReceivesAt m taproot account.val index.val text
      | Err _ => ∀ text, ¬ ReceivesAt m taproot account.val index.val text ⦄ := by
  let path : core_rs.derive.KeyPath := { account, change := false, index, taproot }
  unfold core_rs.claims.receiving_address
  step with derive_one_valid_spec laws w m is path as ⟨ r, h ⟩
  rcases r with key | e
  swap
  · question_mark
    rintro text ⟨valid, publicKey, script, has, -⟩
    exact h valid publicKey script has
  question_mark
  obtain ⟨same, has, valid⟩ := h
  have keyPath : (Meaning.key key).path = receivingPath taproot account.val index.val :=
    congrArg Meaning.path same
  have done : ∀ script : Slice U8, Meaning.bytes script.val = (Meaning.key key).script →
      core_rs.address.address script ⦃ r =>
        match r with
        | Ok t => ∃ text, Holds t text ∧ ReceivesAt m taproot account.val index.val text
        | Err _ => ∀ text, ¬ ReceivesAt m taproot account.val index.val text ⦄ := by
    intro script eq
    apply WP.spec_mono (address_spec script)
    rw [eq]
    rintro (t | e) h
    · obtain ⟨text, addr, holds⟩ := h
      exact ⟨text, holds, valid, (Meaning.key key).publicKey, (Meaning.key key).script,
        by rw [← keyPath]; exact has, addr⟩
    · rintro text ⟨-, pubKey, script', hk, addr⟩
      obtain ⟨sk, pub, hsk, hpub, -, hs⟩ := has
      obtain ⟨sk', pub', hsk', hpub', -, hs'⟩ := hk
      change Bip32.derive m (receivingPath taproot account.val index.val).numbers = some sk' at hsk'
      rw [← keyPath, hsk] at hsk'
      cases Option.some.inj hsk'
      rw [hpub] at hpub'
      cases Option.some.inj hpub'
      change spendingScript taproot sk.k pub = some script' at hs'
      rw [show taproot = (Meaning.key key).path.taproot by rw [keyPath]; rfl, hs] at hs'
      exact h text (by rwa [Option.some.inj hs'])
  have kind : key.path.taproot = taproot := congrArg core_rs.derive.KeyPath.taproot same
  split
  · rename_i tap
    simp only [lift, Std.bind_ok]
    exact done key.tap_script.to_slice (by simp [Meaning.key, kind, tap])
  · rename_i segwit
    simp only [lift, Std.bind_ok]
    step with pay_to_spec key.public_key.to_slice as ⟨ script, hs ⟩
    exact done script.to_slice (by simp [Meaning.key, kind, segwit, hs])

/-! ## All of them -/

theorem fingerprint_is {w : core_rs.derive.Master} {m : Bip32.PrivateKey}
    (is : Derive.IsMaster w m) :
    (walletOf m).fingerprint = Meaning.bytes w.fingerprint.val := by
  obtain ⟨ K, h, e ⟩ := is.fingerprint
  simp [walletOf, h, e]

/-- Without a claim that BIP-32 and the purpose allow, nobody owns the script. -/
theorem no_owner {w : Wallet} {row : Map × Nat} (some_claim : claimsIn w.fingerprint row.2 row.1 ≠ [])
    (h : ∀ path, Claims w.fingerprint row path → ∀ K S, ¬ w.HasKey { path, publicKey := K, script := S })
    (script : List UInt8) (key : Option Key) : ¬ w.Owner row.1 row.2 script key := by
  rcases key with _ | key
  · exact fun o => some_claim o.1
  · rintro ⟨ has, valid, claims, - ⟩
    exact h key.path ⟨ valid, _, claims ⟩ key.publicKey key.script has

theorem derive_all_loop_spec (laws : CurveLaws inst c) (w : core_rs.derive.Master)
    (m : Bip32.PrivateKey) (is : Derive.IsMaster w m) (file : core_rs.psbt.Psbt) (p : Psbt)
    (t : Spec.Transaction) (h : IsFile file p t) (iter : core.ops.range.Range Usize)
    (h_end : iter.end.val = (rows p).length) (space : Slice core_rs.keys.WalletKey) (count : Usize)
    (room : count.val ≤ space.val.length) :
    core_rs.claims.derive_all_loop inst iter c w file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs space count
      ⦃ r space' => space'.val.length = space.val.length ∧
      match r with
      | Ok n => n.val ≤ space.val.length ∧ ∃ added,
          space'.val.take n.val = space.val.take count.val ++ added ∧
          (∀ key ∈ added, (walletOf m).HasKey (Meaning.key key)) ∧
          ∀ row ∈ (rows p).drop iter.start.val, ∀ path, Claims (walletOf m).fingerprint row path →
            ∃ key ∈ added, Meaning.path key.path = path
      | Err _ => space.val.length < count.val + (iter.end.val - iter.start.val) ∨
          ∃ row ∈ rows p, ∀ script key, ¬ (walletOf m).Owner row.1 row.2 script key ⦄ := by
  have fp := fingerprint_is is
  unfold core_rs.claims.derive_all_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  swap
  · have : (rows p).drop iter.start.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [this, WP.spec_ok]
    exact ⟨ rfl, room, [], by simp, by simp, by simp ⟩
  have hi : iter.start.val < (rows p).length := by omega
  have row_in : (rows p)[iter.start.val] ∈ rows p := List.getElem_mem hi
  rw [List.drop_eq_getElem_cons hi]
  simp only [core_rs.derive.Master.impl.fingerprint, Std.bind_ok]
  step with path_at_spec file iter.start w.fingerprint p t h _ (List.getElem?_eq_getElem hi)
    as ⟨ r, h1 ⟩
  rcases r with (_ | path) | e
  · question_mark
    apply WP.spec_mono (derive_all_loop_spec laws w m is file p t h iter' (by rw [he, h_end]) space
      count room)
    rintro ⟨ r, space' ⟩ ⟨ same, h2 ⟩
    refine ⟨ same, ?_ ⟩
    rcases r with n | e
    · obtain ⟨ h3, added, h4, h5, h6 ⟩ := h2
      refine ⟨ h3, added, h4, h5, fun row mem path claims => ?_ ⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · obtain ⟨ -, key, claims ⟩ := claims
        rw [fp, h1] at claims; simp at claims
      · exact h6 row (by rwa [hs]) path claims
    · rcases h2 with h2 | h2
      · left; rw [he, hs] at h2; omega
      · exact .inr h2
  swap
  · question_mark
    refine ⟨ rfl, .inr ⟨ _, row_in, ?_ ⟩ ⟩
    rw [← fp] at h1
    exact no_owner h1.1 fun path claims => absurd claims (h1.2 path)
  question_mark
  split
  · simp only [WP.spec_ok]
    refine ⟨ rfl, .inl ?_ ⟩
    scalar_tac
  rename_i more
  have more : count.val < space.val.length := by scalar_tac
  step with derive_one_spec laws w m is path as ⟨ r, h2 ⟩
  -- The path that a claim gives is the only one.
  have unique : ∀ path', Claims (walletOf m).fingerprint (rows p)[iter.start.val] path' →
      path' = Meaning.path path := by
    rintro path' ⟨ v', key', e' ⟩
    obtain ⟨ v, key, e ⟩ := h1
    rw [fp, e] at e'
    simp only [List.cons.injEq, Claim.mk.injEq, and_true] at e'
    exact (derivation_unique ⟨v, e'.1⟩ ⟨v', rfl⟩ e'.2.2).symm
  rcases r with key | e
  swap
  · question_mark
    refine ⟨ rfl, .inr ⟨ _, row_in, no_owner ?_ fun path' claims K S has => ?_ ⟩ ⟩
    · obtain ⟨ -, key, e ⟩ := h1
      rw [fp, e]; simp
    · rw [unique path' claims] at has
      exact h2 h1.1 K S has
  question_mark
  obtain ⟨ same_path, has ⟩ := h2
  step as ⟨ space1, h3 ⟩
  step as ⟨ count1, h4 ⟩
  have len : space1.val.length = space.val.length := by rw [h3]; simp
  apply WP.spec_mono (derive_all_loop_spec laws w m is file p t h iter' (by rw [he, h_end]) space1
    count1 (by omega))
  rintro ⟨ r, space' ⟩ ⟨ same, h5 ⟩
  refine ⟨ same.trans len, ?_ ⟩
  rcases r with n | e
  · obtain ⟨ h6, added, h7, h8, h9 ⟩ := h5
    refine ⟨ by omega, key :: added, ?_, ?_, fun row mem path' claims => ?_ ⟩
    · have front : space1.val.take count1.val = space.val.take count.val ++ [key] := by
        rw [h3, h4, Slice.set_val_eq, List.take_succ_eq_append_getElem (by simpa using more)]
        simp [List.take_set_of_le]
      rw [h7, front]; simp
    · intro k mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact has
      · exact h8 k mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨ key, by simp, by rw [unique path' claims, same_path] ⟩
      · obtain ⟨ k, mem, e ⟩ := h9 row (by rwa [hs]) path' claims
        exact ⟨ k, by simp [mem], e ⟩
  · rcases h5 with h5 | h5
    · left; rw [he, hs, len] at h5; omega
    · exact .inr h5
termination_by iter.end.val - iter.start.val
decreasing_by all_goals (rw [he, hs]; omega)

/-- The list of keys is as good as the wallet for this file. It is refused only if there is no room for
a key for each input and each output, or if the wallet does not own what the file says it does. -/
theorem derive_claimed_spec (laws : CurveLaws inst c) (w : core_rs.derive.Master)
    (m : Bip32.PrivateKey) (is : Derive.IsMaster w m) (file : core_rs.psbt.Psbt) (p : Psbt)
    (t : Spec.Transaction) (h : IsFile file p t) (space : Slice core_rs.keys.WalletKey) :
    core_rs.claims.derive_claimed inst c w file space ⦃ r _ =>
      match r with
      | Ok wallet => wallet.master = w ∧ SameOwner (Meaning.wallet wallet) (walletOf m) p
      | Err _ => space.val.length < t.inputs.length + t.outputs.length ∨
          ∃ row ∈ rows p, ∀ script key, ¬ (walletOf m).Owner row.1 row.2 script key ⦄ := by
  have count := h.transaction.input_count
  have count' := h.transaction.output_count
  have maps := h.valid.inputMaps
  have maps' := h.valid.outputMaps
  have fp := fingerprint_is is
  have few := h.transaction.unsigned
  have length : (rows p).length = t.inputs.length + t.outputs.length := by simp [rows, maps, maps']
  unfold core_rs.claims.derive_claimed core_rs.claims.derive_all
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.input_count,
    core_rs.unsigned.UnsignedTransaction.impl.output_count]
  have fits : t.inputs.length + t.outputs.length ≤ 128 := by
    have := few.1; have := few.2; simp_all [Spec.maxInputs, Spec.maxOutputs]; omega
  step as ⟨ sum, h_sum ⟩
  step with derive_all_loop_spec laws w m is file p t h { start := 0#usize, «end» := sum }
    (by simp only; omega) space 0#usize (by simp) as ⟨ r, space', same, h1 ⟩
  rcases r with n | e
  swap
  · question_mark
    rcases h1 with h1 | h1
    · left; simp at h1; omega
    · exact .inr h1
  question_mark
  obtain ⟨ small, added, h2, sound, complete ⟩ := h1
  simp only [core_rs.derive.Master.impl.fingerprint, Std.bind_ok]
  step as ⟨ s, h3 ⟩
  have known : s.val = added := by rw [h3]; simpa using h2
  rintro row mem script (_ | key)
  · simp only [Wallet.Owner, Wallet.claims, fp, Meaning.wallet]
  · have claims : ∀ l, (Meaning.wallet { master := w, fingerprint := w.fingerprint, keys := s }).claims row.1
        row.2 = l ↔ (walletOf m).claims row.1 row.2 = l := by
      intro l; simp only [Spec.Wallet.claims, fp, Meaning.wallet]
    constructor
    · rintro ⟨ has, valid, c1, script_is ⟩
      obtain ⟨ k, k_in, rfl ⟩ := List.mem_map.mp has
      refine ⟨ sound k (known ▸ k_in), valid, (claims _).mp ?_, script_is ⟩
      rw [c1, fp]; rfl
    · rintro ⟨ has, valid, c1, script_is ⟩
      obtain ⟨ k, k_in, same_path ⟩ := complete row (by simpa using mem) key.path ⟨ valid, _, c1 ⟩
      have : Meaning.key k = key := by
        obtain ⟨ a, P, ha, ha', ka, sa ⟩ := sound k k_in
        obtain ⟨ b, Q, hb, hb', kb, sb ⟩ := has
        have hp : (Meaning.key k).path = key.path := same_path
        rw [hp, hb] at ha
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj (ha'.symm.trans hb')
        rw [hp] at ka sa
        have hs := Option.some.inj (sa.symm.trans sb)
        have hd := ka.trans kb.symm
        generalize Meaning.key k = x at *
        cases x; cases key
        exact Key.mk.injEq _ _ _ _ _ _ |>.mpr ⟨hp, hd, hs⟩
      refine ⟨ List.mem_map.mpr ⟨ k, known ▸ k_in, this ⟩, valid, (claims _).mpr ?_, script_is ⟩
      rw [c1, fp]; rfl

/-! ## What follows for a review -/

theorem forall₂_of_mem {α β : Type} {R S : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (f : ∀ a ∈ l, ∀ b, R a b → S a b) : List.Forall₂ S l l' := by
  induction h with
  | nil => exact .nil
  | cons r _ ih =>
    exact .cons (f _ (by simp) _ r) (ih fun a mem b => f a (by simp [mem]) b)

variable {a b : Wallet} {p : Psbt}

theorem SameOwner.symm (h : SameOwner a b p) : SameOwner b a p :=
  fun row mem script key => (h row mem script key).symm

theorem spendsOwn_same (h : SameOwner a b p) {m : Map} (mem : m ∈ p.inputs) {i : Spec.Input}
    {o : Spec.Output} {key : Key} (own : SpendsOwn a m i o key) : SpendsOwn b m i o key :=
  { own with owner := (h (m, inBip32Derivation) (by simp [rows, mem]) _ _).mp own.owner }

theorem goesTo_same (h : SameOwner a b p) {m : Map} (mem : m ∈ p.outputs) {used : List KeyPath}
    {o : Spec.Output} {d : Destination} (goes : GoesTo a used m o d) : GoesTo b used m o d := by
  have same := fun key => (h (m, outBip32Derivation) (by simp [rows, mem]) o.script key).mp
  rcases d with path | ⟨ path, text ⟩ | text | data
  · obtain ⟨ key, owner, rest ⟩ := goes; exact ⟨ key, same _ owner, rest ⟩
  · obtain ⟨ key, owner, rest ⟩ := goes; exact ⟨ key, same _ owner, rest ⟩
  · exact ⟨ same _ goes.1, goes.2 ⟩
  · exact ⟨ same _ goes.1, goes.2 ⟩

theorem reviewable_same (h : SameOwner a b p) {file : List UInt8} {t : Spec.Transaction}
    {spent : List (Spec.Output × Key)} {ds : List Destination}
    (r : Reviewable file a p t spent ds) : Reviewable file b p t spent ds :=
  { r with
    spends := forall₂_of_mem r.spends fun (_, _) mem (_, _) own =>
      spendsOwn_same h (List.of_mem_zip mem).1 own
    goesTo := forall₂_of_mem r.goesTo fun (_, _) mem _ goes =>
      goesTo_same h (List.of_mem_zip mem).1 goes }

/-- In a file that may be reviewed, everything that is claimed for the wallet is true. -/
theorem owned {file : List UInt8} {t : Spec.Transaction} {spent : List (Spec.Output × Key)}
    {ds : List Destination} (r : Reviewable file a p t spent ds) (valid : p.For t) :
    ∀ row ∈ rows p, ∃ script key, a.Owner row.1 row.2 script key := by
  intro row mem
  rcases List.mem_append.mp mem with is_in | is_in
  · obtain ⟨ m, m_in, rfl ⟩ := List.mem_map.mp is_in
    obtain ⟨ i, hi, rfl ⟩ := List.getElem_of_mem m_in
    have hi' : i < t.inputs.length := by rw [← valid.inputMaps]; exact hi
    obtain ⟨ ⟨ o, key ⟩, -, own ⟩ := Proofs.row_at r.spends (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi')
    exact ⟨ _, _, own.owner ⟩
  · obtain ⟨ m, m_in, rfl ⟩ := List.mem_map.mp is_in
    obtain ⟨ i, hi, rfl ⟩ := List.getElem_of_mem m_in
    have hi' : i < t.outputs.length := by rw [← valid.outputMaps]; exact hi
    obtain ⟨ d, -, goes ⟩ := Proofs.row_at r.goesTo (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hi')
    rcases d with q | ⟨ q, x ⟩ | x | x
    · obtain ⟨ k, owner, - ⟩ := goes; exact ⟨ _, _, owner ⟩
    · obtain ⟨ k, owner, - ⟩ := goes; exact ⟨ _, _, owner ⟩
    · exact ⟨ _, _, goes.1 ⟩
    · exact ⟨ _, _, goes.1 ⟩

/-- A review of the file `p` for the wallet of the master key `m`. The keys that it holds are as good as
the wallet. -/
structure Ours (review : core_rs.review.Review) (bytes : List UInt8) (m : Bip32.PrivateKey)
    (p : Psbt) (t : Spec.Transaction) (spent : List (Spec.Output × Key)) (ds : List Destination) :
    Prop where
  reviewable : Reviewable bytes (walletOf m) p t spent ds
  is : IsReview review p t spent ds
  same : SameOwner (Meaning.wallet review.wallet) (walletOf m) p
  master : Derive.IsMaster review.wallet.master m

theorem Ours.held {review : core_rs.review.Review} {bytes : List UInt8} {m : Bip32.PrivateKey}
    {t : Spec.Transaction} {spent : List (Spec.Output × Key)} {ds : List Destination}
    (h : Ours review bytes m p t spent ds) :
    Reviewable bytes (Meaning.wallet review.wallet) p t spent ds :=
  reviewable_same h.same.symm h.reviewable

theorem new_spec (laws : CurveLaws inst c) (w : core_rs.derive.Master) (m : Bip32.PrivateKey)
    (is : Derive.IsMaster w m) (file : core_rs.psbt.Psbt) (bytes : List UInt8) (p : Psbt)
    (t : Spec.Transaction) (h : IsFile file p t) (e : p.bytes = bytes)
    (space : Slice core_rs.keys.WalletKey) :
    core_rs.review.Review.new inst c w file space ⦃ r _ =>
      match r with
      | Ok review => ∃ spent ds, Ours review bytes m p t spent ds
      | Err _ => space.val.length < t.inputs.length + t.outputs.length ∨
          ∀ spent ds, ¬ Reviewable bytes (walletOf m) p t spent ds ⦄ := by
  unfold core_rs.review.Review.new
  step with derive_claimed_spec laws w m is file p t h space as ⟨ r, space', h1 ⟩
  rcases r with wallet | e
  swap
  · question_mark
    rcases h1 with h1 | ⟨ row, mem, h1 ⟩
    · exact .inl h1
    · refine .inr fun spent ds r => ?_
      obtain ⟨ script, key, owner ⟩ := owned r h.valid row mem
      exact h1 script key owner
  question_mark
  obtain ⟨ from_w, h1 ⟩ := h1
  step with review_spec file wallet bytes p t h e as ⟨ r, h2 ⟩
  rcases r with review | e
  · obtain ⟨ spent, ds, h3, h4, -, h5 ⟩ := h2
    exact ⟨ spent, ds, reviewable_same h1 h3, h4, by rw [h5]; exact h1,
      by rw [h5, from_w]; exact is ⟩
  · exact .inr fun spent ds r => h2 spent ds (reviewable_same h1.symm r)

end Proofs.Claims
