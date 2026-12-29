import OxivaultSigner.Proofs.Psbt
import OxivaultSigner.Spec.Wallet

/-! # Ownership: the claims in a map, the path in a claim, and the key -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader psbt.Pair)

namespace Proofs

open Spec

/-! ## The claims for this wallet -/

abbrev claimsIn := claimsFor

def claim (c : core_rs.keys.Claim) : Claim :=
  ⟨c.taproot, Meaning.bytes c.data.val, Meaning.bytes c.origin.val⟩

@[step]
theorem tap_derivation_spec (kind : U64) :
    core_rs.keys.tap_derivation kind ⦃ n => n.val = tapDerivation kind.val ⦄ := by
  unfold core_rs.keys.tap_derivation tapDerivation
  have e : kind = core_rs.keys.INPUT_KEY ↔ kind.val = 6 := by
    have fixed : core_rs.keys.INPUT_KEY.val = 6 := by simp [core_rs.keys.INPUT_KEY]
    rw [← fixed]
    exact ⟨congrArg _, UScalar.eq_of_val_eq⟩
  simp only [e]
  split <;> simp

@[step]
theorem as_claim_spec (p : psbt.Pair) (kind : U64) :
    core_rs.keys.as_claim p kind ⦃ c => c.map claim = (pair p).claim kind.val ⦄ := by
  unfold core_rs.keys.as_claim
  simp only [Pair.claim, pair]
  split
  · rename_i eq
    simp [eq, claim]
  rename_i ne
  have diff : p.kind.val ≠ kind.val := fun h => ne (UScalar.eq_of_val_eq h)
  simp only [diff, ite_false]
  step as ⟨ k, h ⟩
  rw [← h]
  split
  · rename_i other
    have diff : p.kind.val ≠ k.val := fun e => by simp [show p.kind = k from UScalar.eq_of_val_eq e] at other
    simp [diff]
  rename_i same
  have eq : p.kind.val = k.val := by simpa using same
  simp only [eq, ite_true]
  step as ⟨ empty, he ⟩
  split
  · rename_i yes
    have nil : p.value.val = [] := List.length_eq_zero_iff.mp (he.mp yes)
    simp [claim, nil, Meaning.bytes]
  · step as ⟨ s, hs ⟩
    simp [claim, hs, Meaning.bytes]

@[step]
theorem starts_with_spec (value fingerprint : Slice U8) (four : fingerprint.val.length = 4) :
    core_rs.keys.starts_with value fingerprint ⦃ r =>
      r = true ↔ (Meaning.bytes value.val).take 4 = Meaning.bytes fingerprint.val ⦄ := by
  unfold core_rs.keys.starts_with
  simp only
  split
  · step as ⟨ s, hs, _ ⟩
    step as ⟨ r, hr ⟩
    rw [hr, hs]
    simp [List.slice, Meaning.bytes, List.map_take]
  · rename_i short
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro e
    have := congrArg List.length e
    simp only [List.length_take, bytes_length, four] at this
    exact short (by scalar_tac)

theorem next_claim_loop_spec (reader : wire.Reader) (kind : U64) (fingerprint : Array U8 4#usize)
    (m : Map) (tail : List UInt8) (f : Fields m) (h : left reader = Map.bytes m ++ tail) :
    core_rs.keys.next_claim_loop reader kind fingerprint ⦃ r after =>
      let claims := claimsIn (Meaning.bytes fingerprint.val) kind.val
      (r = .Ok none ∧ claims m = []) ∨
      ∃ c m', r = .Ok (some c) ∧ claims m = claim c :: claims m' ∧ Fields m' ∧
        left after = Map.bytes m' ++ tail ⦄ := by
  unfold core_rs.keys.next_claim_loop
  step with next_pair_spec reader m tail f h as ⟨ r, r1, h1 ⟩
  rcases h1 with ⟨ rfl, rfl, - ⟩ | ⟨ p, m', rfl, rfl, k, f', h1 ⟩
  · question_mark; exact .inl ⟨ rfl, rfl ⟩
  question_mark
  step as ⟨ candidate, hc ⟩
  simp only [claimsIn, claimsFor, List.filterMap_cons, ← hc]
  rcases candidate with _ | c
  · exact next_claim_loop_spec r1 kind fingerprint m' tail f' h1
  simp only [lift, Std.bind_ok, Option.map_some, List.filter_cons]
  step as ⟨ r, hr ⟩
  rw [Array.val_to_slice] at hr
  split
  · rename_i yes
    simp only [WP.spec_ok, WP.uncurry'_pair]
    refine .inr ⟨ c, m', rfl, ?_, f', h1 ⟩
    simp [claim, hr.mp yes]
  · rename_i no
    have n := mt hr.mpr no
    simp only [beq_iff_eq, claim, n, ite_false]
    exact next_claim_loop_spec r1 kind fingerprint m' tail f' h1
termination_by m.length

/-- The only claim, if there is one, and a refusal if there are more. -/
@[step]
theorem find_claim_spec (map : Slice U8) (kind : U64) (fingerprint : Array U8 4#usize) (m : Map)
    (tail : List UInt8) (f : m.Fits) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.keys.find_claim map kind fingerprint ⦃ r =>
      let claims := claimsIn (Meaning.bytes fingerprint.val) kind.val m
      match r with
      | .Ok none => claims = []
      | .Ok (some c) => claims = [claim c]
      | .Err _ => 2 ≤ claims.length ⦄ := by
  unfold core_rs.keys.find_claim core_rs.keys.next_claim
  step as ⟨ r0, h0 ⟩
  step with next_claim_loop_spec r0 kind fingerprint m tail f.1 (h0.trans h) as ⟨ r, r1, h1 ⟩
  rcases h1 with ⟨ rfl, h1 ⟩ | ⟨ c, m', rfl, h1, f', h1' ⟩
  · question_mark; exact h1
  question_mark
  step with next_claim_loop_spec r1 kind fingerprint m' tail f' h1' as ⟨ r, r2, h2 ⟩
  rcases h2 with ⟨ rfl, h2 ⟩ | ⟨ c', m'', rfl, h2, - ⟩
  · question_mark
    simp [h1, h2]
  · question_mark
    simp [h1, h2]

/-! ## The path in a claim -/

theorem derivation_eq {taproot : Bool} (fingerprint : List UInt8) (path : Spec.KeyPath) (v : path.ForKind taproot) :
    derivation fingerprint path = fingerprint ++ (littleEndian 4 (hardened (if taproot then 86 else 84)) ++
      (littleEndian 4 (hardened 1) ++ (littleEndian 4 (hardened path.account) ++
        (littleEndian 4 (if path.change then 1 else 0) ++ littleEndian 4 path.index)))) := by
  simp [derivation, KeyPath.numbers, v.2]

/-- A path is written in one way only. -/
theorem derivation_unique {taproot : Bool} {fingerprint : List UInt8} {a b : Spec.KeyPath} (ha : a.ForKind taproot)
    (hb : b.ForKind taproot) (h : derivation fingerprint a = derivation fingerprint b) : a = b := by
  have small : ∀ c : Bool, (if c then 1 else 0 : Nat) < 256 ^ 4 := by decide
  rw [derivation_eq _ _ ha, derivation_eq _ _ hb] at h
  have h := List.append_cancel_left (List.append_cancel_left (List.append_cancel_left h))
  obtain ⟨ h1, h ⟩ := unique_littleEndian 4 _ _ _ _
    (by have := ha.1.1; simp only [hardened]; omega) (by have := hb.1.1; simp only [hardened]; omega) h
  obtain ⟨ h2, h ⟩ := unique_littleEndian 4 _ _ _ _ (small _) (small _) h
  have h3 := littleEndian_inj (by have := ha.1.2; omega) (by have := hb.1.2; omega) h
  obtain ⟨ a1, a2, a3, a4 ⟩ := a
  obtain ⟨ b1, b2, b3, b4 ⟩ := b
  simp only [hardened, Nat.add_left_cancel_iff] at h1 h2 h3
  have ea : a4 = taproot := ha.2
  have eb : b4 = taproot := hb.2
  subst h1 h3
  cases a2 <;> cases b2 <;> simp_all

@[step]
theorem purpose_number_spec (taproot : Bool) :
    core_rs.keys.purpose_number taproot ⦃ n => n.val = if taproot then 86 else 84 ⦄ := by
  cases taproot <;> simp [core_rs.keys.purpose_number]

@[step]
theorem read_path_spec (value : Slice U8) (taproot : Bool) :
    core_rs.keys.read_path value taproot ⦃ r =>
      let fingerprint := (Meaning.bytes value.val).take 4
      match r with
      | .Ok path => (Meaning.path path).ForKind taproot ∧
          Meaning.bytes value.val = derivation fingerprint (Meaning.path path)
      | .Err _ => ∀ path : Spec.KeyPath, path.ForKind taproot → fingerprint.length = 4 →
          Meaning.bytes value.val ≠ derivation fingerprint path ⦄ := by
  unfold core_rs.keys.read_path
  step as ⟨ r0, h0 ⟩
  rw [← h0]
  have h31 : core_rs.derive.HARDENED.val = 2 ^ 31 := by simp [core_rs.derive.HARDENED]
  have small : ∀ c : Bool, (if c then 1 else 0 : Nat) < 2 ^ 32 := by decide
  step as ⟨ r, r1, h1 ⟩
  -- `known` follows the reader: what is left of any claim that the bytes could be.
  have known : ∀ (path : Spec.KeyPath) (v : path.ForKind taproot)
      (e : left r0 = derivation ((left r0).take 4) path), left r0 = (left r0).take 4 ++
        (littleEndian 4 (hardened (if taproot then 86 else 84)) ++ (littleEndian 4 (hardened 1) ++
        (littleEndian 4 (hardened path.account) ++
        (littleEndian 4 (if path.change then 1 else 0) ++ littleEndian 4 path.index)))) :=
    fun path v e => by rw [← derivation_eq _ _ v]; exact e
  rcases r with fp | e
  swap
  · question_mark
    exact fun path v four e => h1 _ _ four (known path v e)
  question_mark
  obtain ⟨ g1, h1 ⟩ := h1
  have fp_is : (left r0).take 4 = Meaning.bytes fp.val := by
    rw [h1]; exact List.take_left' g1
  rw [fp_is] at known ⊢
  replace known := fun (path : Spec.KeyPath) (v : path.ForKind taproot)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    List.append_cancel_left (h1.symm.trans (known path v e))
  have lim : ∀ n < 2 ^ 31, hardened n < 2 ^ 32 := fun n h => by simp only [hardened]; omega
  step as ⟨ r, r2, h2 ⟩
  rcases r with purpose | e
  swap
  · question_mark
    exact fun path v _ e => h2 _ _ (lim (if taproot then 86 else 84) (by split <;> decide)) (known path v e)
  question_mark
  obtain ⟨ g2, h2 ⟩ := h2
  replace known := fun (path : Spec.KeyPath) (v : path.ForKind taproot)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    unique_littleEndian 4 _ _ _ _ g2 (lim (if taproot then 86 else 84) (by split <;> decide)) (h2.symm.trans (known path v e))
  step as ⟨ shared, hshared ⟩
  split
  · rename_i yes
    simp only [WP.spec_ok]
    intro path v _ e
    have wrong := (known path v e).1
    have actual : purpose.val = 2 ^ 31 + 48 := by
      rw [yes, hshared, h31]
    change purpose.val = _ at wrong
    rw [actual] at wrong
    cases taproot <;> simp [hardened] at wrong
  step as ⟨ r, r3, h3 ⟩
  rcases r with coin | e
  swap
  · question_mark
    exact fun path v _ e => h3 _ _ (lim 1 (by decide)) (known path v e).2
  question_mark
  obtain ⟨ g3, h3 ⟩ := h3
  replace known := fun (path : Spec.KeyPath) (v : path.ForKind taproot)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    And.intro (known path v e).1
      (unique_littleEndian 4 _ _ _ _ g3 (lim 1 (by decide)) (h3.symm.trans (known path v e).2))
  step as ⟨ r, r4, h4 ⟩
  rcases r with account | e
  swap
  · question_mark
    exact fun path v _ e => h4 _ _ (lim _ v.1.1) (known path v e).2.2
  question_mark
  obtain ⟨ g4, h4 ⟩ := h4
  replace known := fun (path : Spec.KeyPath) (v : path.ForKind taproot)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    let k := known path v e
    And.intro k.1 (And.intro k.2.1
      (unique_littleEndian 4 _ _ _ _ g4 (lim _ v.1.1) (h4.symm.trans k.2.2)))
  step as ⟨ r, r5, h5 ⟩
  rcases r with branch | e
  swap
  · question_mark
    exact fun path v _ e => h5 _ _ (small path.change) (known path v e).2.2.2
  question_mark
  obtain ⟨ g5, h5 ⟩ := h5
  replace known := fun (path : Spec.KeyPath) (v : path.ForKind taproot)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    let k := known path v e
    And.intro k.1 (And.intro k.2.1 (And.intro k.2.2.1
      (unique_littleEndian 4 _ _ _ _ g5 (small path.change) (h5.symm.trans k.2.2.2))))
  have index_fits : ∀ path : Spec.KeyPath, path.ForKind taproot → path.index < 2 ^ 32 :=
    fun path v => by have := v.1.2; omega
  step as ⟨ r, r6, h6 ⟩
  rcases r with index | e
  swap
  · question_mark
    exact fun path v _ e => h6 _ [] (index_fits path v)
      ((known path v e).2.2.2.2.trans (List.append_nil _).symm)
  question_mark
  obtain ⟨ g6, h6 ⟩ := h6
  replace known := fun (path : Spec.KeyPath) (v : path.ForKind taproot)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    let k := known path v e
    And.intro k.1 (And.intro k.2.1 (And.intro k.2.2.1 (And.intro k.2.2.2.1
      (unique_littleEndian 4 _ _ _ _ g6 (index_fits path v)
        (h6.symm.trans (k.2.2.2.2.trans (List.append_nil _).symm))))))
  step as ⟨ r, h7 ⟩
  rcases r with u | e
  swap
  · question_mark
    exact fun path v _ e => h7 (known path v e).2.2.2.2.2
  question_mark
  simp only [hardened] at known
  step as ⟨ number, hn ⟩
  have bound : number.val ≤ 86 := by rw [hn]; split <;> decide
  step as ⟨ c1, hc1 ⟩
  split
  · simp only [WP.spec_ok]
    intro path v _ e
    have := (known path v e).1
    scalar_tac
  step as ⟨ c2, hc2 ⟩
  split
  · simp only [WP.spec_ok]
    intro path v _ e
    have := (known path v e).2.1
    scalar_tac
  split
  · simp only [WP.spec_ok]
    intro path v _ e
    have := (known path v e).2.2.1
    scalar_tac
  split
  · simp only [WP.spec_ok]
    intro path v _ e
    have := (known path v e).2.2.2.1
    split at this <;> scalar_tac
  split
  · simp only [WP.spec_ok]
    intro path v _ e
    have := (known path v e).2.2.2.2.1
    have := v.1.2
    scalar_tac
  step as ⟨ a, ha ⟩
  have branch_is : branch.val = if decide (branch = 1#u32) then 1 else 0 := by
    by_cases b : branch = 1#u32
    · simp [b]
    · have : branch.val ≠ 1 := fun h => b (UScalar.eq_of_val_eq h)
      simp only [b, decide_false, Bool.false_eq_true, ite_false]
      scalar_tac
  clear known
  rename_i q1 q2 q3 q4 q5 q6
  have q1 : purpose.val = c1.val := by simpa using q1
  have q2 : coin.val = c2.val := by simpa using q2
  rw [UScalar.lt_equiv, h31] at q3
  rw [ge_iff_le, UScalar.le_equiv, h31] at q5
  rw [h31] at hc1 hc2 ha
  have fixed : purpose.val = hardened (if taproot then 86 else 84) ∧ coin.val = hardened 1 ∧ account.val = hardened a.val := by
    simp only [hardened]
    exact ⟨ by rw [q1, hc1, hn], by rw [q2, hc2], by omega ⟩
  have g4 : account.val < 2 ^ 32 := g4
  have valid : (Meaning.path { account := a, change := branch = 1#u32, index, taproot }).ForKind taproot := by
    refine ⟨ ?_, rfl ⟩
    show a.val < 2 ^ 31 ∧ index.val < 2 ^ 31
    omega
  refine ⟨ valid, ?_ ⟩
  rw [derivation_eq _ _ valid, h1, h2, h3, h4, h5, h6, h7, List.append_nil]
  simp only [id, fixed]
  rw [branch_is]; rfl

/-! ## The key -/

@[step]
theorem pay_to_spec (public_key : Slice U8) :
    core_rs.keys.pay_to public_key ⦃ s =>
      Meaning.bytes s.val = p2wpkh (Meaning.bytes public_key.val) ⦄ := by
  unfold core_rs.keys.pay_to
  step as ⟨ script, h1 ⟩
  step as ⟨ s, back, h2, h2', h_back ⟩
  step as ⟨ a, ha ⟩
  simp only [lift, Std.bind_ok]
  have e1 : s.len = a.to_slice.len := by scalar_tac
  simp only [core.slice.Slice.copy_from_slice, e1, ite_true, Std.bind_ok, WP.spec_ok]
  rw [h_back, h1, p2wpkh, ← ha]
  have len : a.val.length = 20 := by simp
  have whole : (((Array.repeat 22#usize 0#u8).set 1#usize 20#u8).val).setSlice! 2 a.to_slice.val =
      [0#u8, 20#u8] ++ a.val := by
    rw [Array.set_val_eq, Array.repeat_val, Array.val_to_slice]
    simp [List.setSlice!, List.replicate, len]
  refine (congrArg Meaning.bytes whole).trans ?_
  rw [Meaning.bytes, List.map_append]; rfl

theorem path_eq (a b : core_rs.derive.KeyPath) : Meaning.path a = Meaning.path b ↔ a = b := by
  constructor
  · intro h
    obtain ⟨ a1, a2, a3, a4 ⟩ := a
    obtain ⟨ b1, b2, b3, b4 ⟩ := b
    simp only [Meaning.path, Spec.KeyPath.mk.injEq] at h
    simp only [core_rs.derive.KeyPath.mk.injEq]
    exact ⟨ UScalar.eq_of_val_eq h.1, h.2.1, UScalar.eq_of_val_eq h.2.2.1, h.2.2.2 ⟩
  · exact congrArg _

@[step]
theorem path_eq_spec (a b : core_rs.derive.KeyPath) :
    core_rs.derive.KeyPath.Insts.CoreCmpPartialEqKeyPath.eq a b ⦃ r =>
      r = true ↔ Meaning.path a = Meaning.path b ⦄ := by
  unfold core_rs.derive.KeyPath.Insts.CoreCmpPartialEqKeyPath.eq
  rw [path_eq]
  obtain ⟨ a1, a2, a3, a4 ⟩ := a
  obtain ⟨ b1, b2, b3, b4 ⟩ := b
  repeat' first | split | solve | simp_all

@[step]
theorem same_origin_spec (key : core_rs.keys.WalletKey) (pk : Slice U8) :
    core_rs.keys.same_origin key pk ⦃ r =>
      r = true ↔ (Meaning.key key).publicKey = Meaning.bytes pk.val ⦄ := by
  unfold core_rs.keys.same_origin
  split
  · rename_i yes
    step as ⟨ s, hs ⟩
    step as ⟨ b, hb ⟩
    simpa [Meaning.key, originKey, yes, hs, Array.val_to_slice, Meaning.bytes] using hb
  · rename_i no
    simp only [lift, Std.bind_ok]
    step as ⟨ b, hb ⟩
    simpa [Meaning.key, originKey, no, Array.val_to_slice] using hb

@[step]
theorem same_script_spec (key : core_rs.keys.WalletKey) (script : Slice U8) :
    core_rs.keys.same_script key script ⦃ r =>
      r = true ↔ Meaning.bytes script.val = (Meaning.key key).script ⦄ := by
  unfold core_rs.keys.same_script
  split
  · rename_i yes
    simp only [lift, Std.bind_ok]
    step as ⟨ b, hb ⟩
    simpa [Meaning.key, yes, Array.val_to_slice] using hb
  · rename_i no
    simp only [lift, Std.bind_ok]
    step as ⟨ s, hs ⟩
    step as ⟨ b, hb ⟩
    simpa [Meaning.key, no, Array.val_to_slice, hs] using hb

def Matches (path : core_rs.derive.KeyPath) (pk script : Slice U8) (key : core_rs.keys.WalletKey) : Prop :=
  Meaning.path key.path = Meaning.path path ∧
  (Meaning.key key).publicKey = Meaning.bytes pk.val ∧
  Meaning.bytes script.val = (Meaning.key key).script

def Lookup (known : List core_rs.keys.WalletKey) (path : core_rs.derive.KeyPath)
    (pk script : Slice U8) : core.result.Result core_rs.keys.WalletKey refusal.Refusal → Prop
  | .Ok key => key ∈ known ∧ Matches path pk script key
  | .Err _ => ∀ key ∈ known, ¬ Matches path pk script key

theorem own_key_loop_spec (iter : core.slice.iter.Iter core_rs.keys.WalletKey)
    (path : core_rs.derive.KeyPath) (pk script : Slice U8) (reason : refusal.Refusal) :
    core_rs.keys.own_key_loop iter path pk script reason ⦃ r =>
      Lookup (iter.slice.val.drop iter.i) path pk script r ⦄ := by
  unfold core_rs.keys.own_key_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ more, rfl, h1, h2 ⟩ | ⟨ done, rfl ⟩
  · rw [List.drop_eq_getElem_cons more]
    have skip : ∀ why, ¬ Matches path pk script iter.slice.val[iter.i] →
        core_rs.keys.own_key_loop iter' path pk script why ⦃ r =>
        Lookup (iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1)) path pk script r ⦄ := by
      intro why no
      apply WP.spec_mono (own_key_loop_spec iter' path pk script why)
      rw [h1, h2]
      rintro (key|e) h
      · exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · intro key mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact no
        · exact h _ mem
    simp only
    step as ⟨ b, hb ⟩
    split
    · rename_i yes
      step as ⟨ b1, hb1 ⟩
      split
      · rename_i origin
        step as ⟨ b2, hb2 ⟩
        split
        · rename_i script_ok
          simp only [WP.spec_ok]
          exact ⟨List.mem_cons_self, hb.mp yes, hb1.mp origin, hb2.mp script_ok⟩
        · rename_i no
          exact skip _ fun h => no (hb2.mpr h.2.2)
      · rename_i no
        exact skip _ fun h => no (hb1.mpr h.2.1)
    · rename_i no
      exact skip _ fun h => no (hb.mpr h.1)
  · simp [Lookup, List.drop_eq_nil_of_le (show iter.slice.val.length ≤ iter.i by omega)]
termination_by iter.slice.val.length - iter.i
decreasing_by simp_all; omega

@[step]
theorem own_key_spec (known : Slice core_rs.keys.WalletKey) (path : core_rs.derive.KeyPath)
    (pk script : Slice U8) :
    core_rs.keys.own_key known path pk script ⦃ r => Lookup known.val path pk script r ⦄ := by
  unfold core_rs.keys.own_key
  step as ⟨ iter, h1, h2 ⟩
  apply WP.spec_mono (own_key_loop_spec iter path pk script _)
  simp [h1, h2]

/-! ## Whose script it is -/

theorem claims_are (w : core_rs.keys.Wallet) (m : Map) (type : Nat) :
    (Meaning.wallet w).claims m type = claimsIn (Meaning.bytes w.fingerprint.val) type m := rfl

/-- The path that the file gives for this wallet, whether or not the claim is true. -/
@[step]
theorem claimed_path_spec (map : Slice U8) (kind : U64) (fingerprint : Array U8 4#usize) (m : Map)
    (tail : List UInt8) (f : m.Fits) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.keys.claimed_path map kind fingerprint ⦃ r =>
      let claims := claimsIn (Meaning.bytes fingerprint.val) kind.val m
      match r with
      | .Ok none => claims = []
      | .Ok (some path) => (Meaning.path path).Valid ∧ ∃ key, claims =
          [⟨path.taproot, key, derivation (Meaning.bytes fingerprint.val) (Meaning.path path)⟩]
      | .Err _ => claims ≠ [] ∧ ∀ (path : Spec.KeyPath) key, path.Valid → claims ≠
          [⟨path.taproot, key, derivation (Meaning.bytes fingerprint.val) path⟩] ⦄ := by
  unfold core_rs.keys.claimed_path
  have four : (Meaning.bytes fingerprint.val).length = 4 := by simp [bytes_length]
  step with find_claim_spec map kind fingerprint m tail f h as ⟨ r, h1 ⟩
  rcases r with (_ | c) | e
  · question_mark; exact h1
  swap
  · question_mark
    exact ⟨ fun e => by simp [e] at h1, fun _ _ _ e => by simp [e] at h1 ⟩
  question_mark
  have mine : (Meaning.bytes c.origin.val).take 4 = Meaning.bytes fingerprint.val := by
    have : claim c ∈ claimsIn (Meaning.bytes fingerprint.val) kind.val m := by rw [h1]; simp
    exact beq_iff_eq.mp (List.mem_filter.mp this).2
  step as ⟨ r, h2 ⟩
  rw [mine] at h2
  rcases r with path | e
  · question_mark
    refine ⟨ h2.1.1, Meaning.bytes c.data.val, ?_ ⟩
    have ht : path.taproot = c.taproot := h2.1.2
    rw [h1, ← h2.2, ht]; rfl
  · question_mark
    refine ⟨ by simp [h1], fun path key v e => ?_ ⟩
    have same := h1.symm.trans e
    simp only [claim, List.cons.injEq, Claim.mk.injEq, and_true] at same
    exact h2 path ⟨v, same.1.symm⟩ four same.2.2


/-! ## The fields of BIP-371 -/

theorem input_kind (kind : U64) : kind = core_rs.keys.INPUT_KEY ↔ kind.val = 6 := by
  have fixed : core_rs.keys.INPUT_KEY.val = 6 := by simp [core_rs.keys.INPUT_KEY]
  rw [← fixed]
  exact ⟨congrArg _, UScalar.eq_of_val_eq⟩

@[step]
theorem internal_key_spec (kind : U64) :
    core_rs.keys.internal_key kind ⦃ n => n.val = internalKey kind.val ⦄ := by
  unfold core_rs.keys.internal_key internalKey
  simp only [input_kind]
  split <;> simp

theorem check_internal_spec (map : Slice U8) (kind : U64) (taproot : Bool) (data : Slice U8)
    (m : Map) (tail : List UInt8) (f : m.Fits) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.keys.check_internal map kind taproot data ⦃ r =>
      let good := m.Internal kind.val taproot (Meaning.bytes data.val)
      match r with
      | .Ok _ => good
      | .Err _ => ¬ good ⦄ := by
  unfold core_rs.keys.check_internal
  step as ⟨ field, hf ⟩
  step with find_spec map field m tail f h as ⟨ r, hr ⟩
  rw [hf] at hr
  rcases r with value | e
  swap
  · question_mark; exact hr _
  question_mark
  have iff : m.Internal kind.val taproot (Meaning.bytes data.val) ↔
      value.map (fun s => Meaning.bytes s.val) = (if taproot then some (Meaning.bytes data.val) else none) :=
    ⟨has_unique hr, fun e => by unfold Map.Internal; rw [← e]; exact hr⟩
  simp only [iff]
  cases value <;> cases taproot <;> simp
  step as ⟨ b, hb ⟩
  split <;> simp_all

@[step]
theorem key_only_spec (p : psbt.Pair) (kind : U64) :
    core_rs.keys.key_only p kind ⦃ b => b = true ↔ (pair p).KeyOnly kind.val ⦄ := by
  unfold core_rs.keys.key_only
  step as ⟨ d, hd ⟩
  have eq (x y : U64) : x = y ↔ x.val = y.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
  have eq8 (x y : U8) : x = y ↔ x.val = y.val := ⟨congrArg _, UScalar.eq_of_val_eq⟩
  have six : core_rs.keys.INPUT_KEY.val = 6 := by simp [core_rs.keys.INPUT_KEY]
  simp only [Pair.KeyOnly, pair, ← hd, bne_iff_ne, eq, six]
  split
  · rename_i same
    step as ⟨ b, hb ⟩
    split
    · rename_i empty
      have nil : p.value.val = [] := List.length_eq_zero_iff.mp (hb.mp empty)
      simp [same, nil, Meaning.bytes]
    · rename_i more
      have lt : 0 < p.value.val.length := by scalar_tac
      step as ⟨ first, hf ⟩
      have one : (Meaning.bytes p.value.val).take 1 = [0] ↔ first = 0#u8 := by
        rw [hf]
        simp only [Meaning.bytes, ← List.map_take, List.take_succ_eq_append_getElem lt,
          List.take_zero, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        exact byte_injective.eq_iff
      simp only [same, one, true_implies]
      split_ifs <;> simp_all [eq8, six]
  · rename_i diff
    split_ifs <;> simp_all [eq8, six]

theorem check_fields_loop_spec (kind : U64) (m : Map) (tail : List UInt8) (reader : wire.Reader)
    (f : Fields m) (h : left reader = Map.bytes m ++ tail) :
    core_rs.keys.check_fields_loop kind reader ⦃ r =>
      match r with
      | .Ok _ => m.KeyOnly kind.val
      | .Err _ => ¬ m.KeyOnly kind.val ⦄ := by
  unfold core_rs.keys.check_fields_loop
  step with next_pair_spec reader m tail f h as ⟨ r, r1, h1 ⟩
  rcases h1 with ⟨ rfl, rfl, - ⟩ | ⟨ p, m', rfl, rfl, k, f', h1 ⟩
  · question_mark; simp [Map.KeyOnly]
  question_mark
  step as ⟨ b, hb ⟩
  cases b
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact fun allowed => Bool.false_ne_true (hb.mpr (allowed _ List.mem_cons_self))
  · simp only [ite_true]
    apply WP.spec_mono (check_fields_loop_spec kind m' tail r1 f' h1)
    rintro (_ | _) h2 <;> simpa [Map.KeyOnly, hb.mp rfl] using h2
termination_by m.length

theorem check_fields_spec (map : Slice U8) (kind : U64)
    (m : Map) (tail : List UInt8) (f : m.Fits) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.keys.check_fields map kind ⦃ r =>
      match r with
      | .Ok _ => m.KeyOnly kind.val
      | .Err _ => ¬ m.KeyOnly kind.val ⦄ := by
  unfold core_rs.keys.check_fields
  step as ⟨ r, hr ⟩
  exact check_fields_loop_spec kind m tail r f.1 (hr.trans h)

theorem owner_unique {w : Spec.Wallet} {m : Map} {type : Nat} {script : List UInt8}
    {a b : Option Key} (ha : w.Owner m type script a) (hb : w.Owner m type script b) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · have := hb.2.2.1; rw [ha.1] at this; simp at this
  · have := ha.2.2.1; rw [hb.1] at this; simp at this
  · have h := ha.2.2.1.symm.trans hb.2.2.1
    simp only [List.cons.injEq, Claim.mk.injEq, and_true] at h
    have hp := derivation_unique ⟨ha.2.1, h.1⟩ ⟨hb.2.1, rfl⟩ h.2.2
    have hs := ha.2.2.2.1.symm.trans hb.2.2.2.1
    cases a; cases b
    simp only [Option.some.injEq, Key.mk.injEq]
    exact ⟨hp, h.2.1, hs⟩

@[step]
theorem owner_spec (map : Slice U8) (kind : U64) (script : Slice U8) (w : core_rs.keys.Wallet)
    (m : Map) (tail : List UInt8) (f : m.Fits) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.keys.owner map kind script w ⦃ r =>
      let Owner := (Meaning.wallet w).Owner m kind.val (Meaning.bytes script.val)
      match r with
      | .Ok key => Owner (key.map Meaning.key)
      | .Err _ => ∀ key, ¬ Owner key ⦄ := by
  unfold core_rs.keys.owner
  have four : (Meaning.bytes w.fingerprint.val).length = 4 := by simp [bytes_length]
  step with check_fields_spec map kind m tail f h as ⟨ r, fields ⟩
  rcases r with u|e
  swap
  · question_mark
    rintro (_ | key) o
    · exact fields o.2
    · exact fields o.2.2.2.2.1
  question_mark
  step with find_claim_spec map kind w.fingerprint m tail f h as ⟨ r, h1 ⟩
  rw [← claims_are] at h1
  rcases r with (_ | c) | e
  · question_mark; exact ⟨h1, fields⟩
  swap
  · question_mark
    rintro (_ | key) o
    · rw [o.1] at h1; simp at h1
    · rw [o.2.2.1] at h1; simp at h1
  question_mark
  have mine : (Meaning.bytes c.origin.val).take 4 = Meaning.bytes w.fingerprint.val := by
    have : claim c ∈ (Meaning.wallet w).claims m kind.val := by rw [h1]; simp
    exact beq_iff_eq.mp (List.mem_filter.mp this).2
  have known : ∀ key, (Meaning.wallet w).Owner m kind.val (Meaning.bytes script.val) key →
      ∃ k ∈ w.keys.val, (Meaning.path k.path).ForKind c.taproot ∧
        (Meaning.key k).publicKey = Meaning.bytes c.data.val ∧
        Meaning.bytes c.origin.val =
          derivation (Meaning.bytes w.fingerprint.val) (Meaning.path k.path) ∧
        Meaning.bytes script.val = (Meaning.key k).script ∧
        m.Internal kind.val c.taproot (Meaning.bytes c.data.val) := by
    rintro (_ | key) o
    · rw [o.1] at h1; simp at h1
    · obtain ⟨ o1, o2, o3, hs, -, hi ⟩ := o
      obtain ⟨ k, hk, rfl ⟩ := List.mem_map.mp o1
      have same := h1.symm.trans o3
      simp only [claim, List.cons.injEq, Claim.mk.injEq, and_true] at same
      exact ⟨ k, hk, ⟨o2, same.1.symm⟩, same.2.1.symm, same.2.2, hs,
        by rw [same.1, same.2.1]; exact hi ⟩
  step as ⟨ r, h2 ⟩
  rw [mine] at h2
  rcases r with path | e
  swap
  · question_mark
    intro key o
    obtain ⟨ k, -, v, -, hv, - ⟩ := known key o
    exact h2 _ v four hv
  question_mark
  obtain ⟨ valid, h2 ⟩ := h2
  step with check_internal_spec map kind c.taproot c.data m tail f h as ⟨ r, hi ⟩
  rcases r with u|e
  swap
  · question_mark
    intro key o
    obtain ⟨ -, -, -, -, -, -, yes ⟩ := known key o
    exact hi yes
  question_mark
  step as ⟨ r, h3 ⟩
  rcases r with key | e
  swap
  · question_mark
    intro key o
    obtain ⟨ k, hk, v, hd, hv, hs, - ⟩ := known key o
    exact h3 k hk ⟨derivation_unique v valid (hv.symm.trans h2), hd, hs⟩
  question_mark
  obtain ⟨ hk, same_path, same_key, hs ⟩ := h3
  have hp : (Meaning.key key).path = Meaning.path path := same_path
  refine ⟨List.mem_map_of_mem hk, by rw [hp]; exact valid.1, ?_, hs, fields, ?_⟩
  · rw [h1, hp, valid.2, same_key]
    exact congrArg (fun x => [Claim.mk c.taproot (Meaning.bytes c.data.val) x]) h2
  · rw [hp, valid.2, same_key]; exact hi

end Proofs
