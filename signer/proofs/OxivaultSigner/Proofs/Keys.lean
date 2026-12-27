import OxivaultSigner.Proofs.Psbt
import OxivaultSigner.Spec.Wallet

/-! # Ownership: the claims in a map, the path in a claim, and the key -/

open Aeneas Aeneas.Std Result
open core_rs (refusal.Refusal wire.Reader psbt.Pair)

namespace Proofs

open Spec

/-! ## The claims for this wallet -/

/-- The fields among `m` that claim something for the wallet with this fingerprint. -/
def claimsIn (fingerprint : List UInt8) (type : Nat) (m : Map) : List Pair :=
  (m.fields type).filter fun p => p.value.take 4 == fingerprint

theorem claims_cons (fingerprint : List UInt8) (type : Nat) (p : Pair) (m : Map) :
    claimsIn fingerprint type (p :: m) =
      (if p.type = type ∧ p.value.take 4 = fingerprint then [p] else []) ++
        claimsIn fingerprint type m := by
  simp only [claimsIn, Map.fields, List.filter_cons]
  by_cases h : p.type = type <;> by_cases h' : p.value.take 4 = fingerprint <;> simp [h, h']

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
      ∃ c m', r = .Ok (some c) ∧ claims m = pair c :: claims m' ∧ Fields m' ∧
        left after = Map.bytes m' ++ tail ⦄ := by
  unfold core_rs.keys.next_claim_loop
  step with next_pair_spec reader m tail f h as ⟨ r, r1, h1 ⟩
  rcases h1 with ⟨ rfl, rfl, - ⟩ | ⟨ p, m', rfl, rfl, k, f', h1 ⟩
  · question_mark; exact .inl ⟨ rfl, rfl ⟩
  question_mark
  have skip : ¬ ((pair p).type = kind.val ∧
      (pair p).value.take 4 = Meaning.bytes fingerprint.val) →
      core_rs.keys.next_claim_loop r1 kind fingerprint ⦃ r after =>
      let claims := claimsIn (Meaning.bytes fingerprint.val) kind.val
      (r = .Ok none ∧ claims (pair p :: m') = []) ∨
      ∃ c m'', r = .Ok (some c) ∧ claims (pair p :: m') = pair c :: claims m'' ∧ Fields m'' ∧
        left after = Map.bytes m'' ++ tail ⦄ := by
    intro n
    simp only [claims_cons, n, ite_false, List.nil_append]
    exact next_claim_loop_spec r1 kind fingerprint m' tail f' h1
  split
  · rename_i same
    simp only [lift, Std.bind_ok]
    step as ⟨ r, hr ⟩
    rw [Array.val_to_slice] at hr
    split
    · rename_i yes
      simp only [WP.spec_ok, WP.uncurry'_pair]
      refine .inr ⟨ p, m', rfl, ?_, f', h1 ⟩
      rw [claims_cons, ite_eq_left ⟨ congrArg UScalar.val same, hr.mp yes ⟩]; rfl
    · rename_i no
      exact skip fun h => no (hr.mpr h.2)
  · rename_i other
    exact skip fun h => other (UScalar.eq_of_val_eq h.1)
termination_by m.length

/-- The only claim, if there is one, and a refusal if there are more. -/
@[step]
theorem find_claim_spec (map : Slice U8) (kind : U64) (fingerprint : Array U8 4#usize) (m : Map)
    (tail : List UInt8) (f : m.Fits) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.keys.find_claim map kind fingerprint ⦃ r =>
      let claims := claimsIn (Meaning.bytes fingerprint.val) kind.val m
      match r with
      | .Ok none => claims = []
      | .Ok (some c) => claims = [pair c]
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

theorem derivation_eq (fingerprint : List UInt8) (path : Spec.KeyPath) (v : path.Bip84) :
    derivation fingerprint path = fingerprint ++ (littleEndian 4 (hardened 84) ++
      (littleEndian 4 (hardened 1) ++ (littleEndian 4 (hardened path.account) ++
        (littleEndian 4 (if path.change then 1 else 0) ++ littleEndian 4 path.index)))) := by
  simp [derivation, KeyPath.numbers, v.2]

/-- A path is written in one way only. -/
theorem derivation_unique {fingerprint : List UInt8} {a b : Spec.KeyPath} (ha : a.Bip84)
    (hb : b.Bip84) (h : derivation fingerprint a = derivation fingerprint b) : a = b := by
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
  have ea : a4 = false := ha.2
  have eb : b4 = false := hb.2
  subst h1 h3
  cases a2 <;> cases b2 <;> simp_all

@[step]
theorem read_path_spec (value : Slice U8) :
    core_rs.keys.read_path value ⦃ r =>
      let fingerprint := (Meaning.bytes value.val).take 4
      match r with
      | .Ok path => (Meaning.path path).Bip84 ∧
          Meaning.bytes value.val = derivation fingerprint (Meaning.path path)
      | .Err _ => ∀ path : Spec.KeyPath, path.Bip84 → fingerprint.length = 4 →
          Meaning.bytes value.val ≠ derivation fingerprint path ⦄ := by
  unfold core_rs.keys.read_path
  step as ⟨ r0, h0 ⟩
  rw [← h0]
  have h31 : core_rs.derive.HARDENED.val = 2 ^ 31 := by simp [core_rs.derive.HARDENED]
  have small : ∀ c : Bool, (if c then 1 else 0 : Nat) < 2 ^ 32 := by decide
  step as ⟨ r, r1, h1 ⟩
  -- `known` follows the reader: what is left of any claim that the bytes could be.
  have known : ∀ (path : Spec.KeyPath) (v : path.Bip84)
      (e : left r0 = derivation ((left r0).take 4) path), left r0 = (left r0).take 4 ++
        (littleEndian 4 (hardened 84) ++ (littleEndian 4 (hardened 1) ++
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
  replace known := fun (path : Spec.KeyPath) (v : path.Bip84)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    List.append_cancel_left (h1.symm.trans (known path v e))
  have lim : ∀ n < 2 ^ 31, hardened n < 2 ^ 32 := fun n h => by simp only [hardened]; omega
  step as ⟨ r, r2, h2 ⟩
  rcases r with purpose | e
  swap
  · question_mark
    exact fun path v _ e => h2 _ _ (lim 84 (by decide)) (known path v e)
  question_mark
  obtain ⟨ g2, h2 ⟩ := h2
  replace known := fun (path : Spec.KeyPath) (v : path.Bip84)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    unique_littleEndian 4 _ _ _ _ g2 (lim 84 (by decide)) (h2.symm.trans (known path v e))
  step as ⟨ r, r3, h3 ⟩
  rcases r with coin | e
  swap
  · question_mark
    exact fun path v _ e => h3 _ _ (lim 1 (by decide)) (known path v e).2
  question_mark
  obtain ⟨ g3, h3 ⟩ := h3
  replace known := fun (path : Spec.KeyPath) (v : path.Bip84)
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
  replace known := fun (path : Spec.KeyPath) (v : path.Bip84)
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
  replace known := fun (path : Spec.KeyPath) (v : path.Bip84)
      (e : left r0 = derivation (Meaning.bytes fp.val) path) =>
    let k := known path v e
    And.intro k.1 (And.intro k.2.1 (And.intro k.2.2.1
      (unique_littleEndian 4 _ _ _ _ g5 (small path.change) (h5.symm.trans k.2.2.2))))
  have index_fits : ∀ path : Spec.KeyPath, path.Bip84 → path.index < 2 ^ 32 :=
    fun path v => by have := v.1.2; omega
  step as ⟨ r, r6, h6 ⟩
  rcases r with index | e
  swap
  · question_mark
    exact fun path v _ e => h6 _ [] (index_fits path v)
      ((known path v e).2.2.2.2.trans (List.append_nil _).symm)
  question_mark
  obtain ⟨ g6, h6 ⟩ := h6
  replace known := fun (path : Spec.KeyPath) (v : path.Bip84)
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
  have fixed : purpose.val = hardened 84 ∧ coin.val = hardened 1 ∧ account.val = hardened a.val := by
    simp only [hardened]
    exact ⟨ by rw [q1, hc1], by rw [q2, hc2], by omega ⟩
  have g4 : account.val < 2 ^ 32 := g4
  have valid : (Meaning.path { account := a, change := branch = 1#u32, index, taproot := false }).Bip84 := by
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
theorem own_key_loop_spec (iter : core.slice.iter.Iter core_rs.keys.WalletKey)
    (path : core_rs.derive.KeyPath) (public_key : Slice U8) :
    core_rs.keys.own_key_loop iter path public_key ⦃ r =>
      let rest := iter.slice.val.drop iter.i
      match r with
      | .Ok key => key ∈ rest ∧ Meaning.path key.path = Meaning.path path ∧
          Meaning.bytes key.public_key.val = Meaning.bytes public_key.val
      | .Err _ => ∀ key ∈ rest, Meaning.path key.path = Meaning.path path →
          Meaning.bytes key.public_key.val ≠ Meaning.bytes public_key.val ⦄ := by
  unfold core_rs.keys.own_key_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ more, rfl, h1, h2 ⟩ | ⟨ done, rfl ⟩
  · rw [List.drop_eq_getElem_cons more]
    have next : iter'.slice.val.drop iter'.i = iter.slice.val.drop (iter.i + 1) := by rw [h1, h2]
    have skip : ¬ (Meaning.path iter.slice.val[iter.i].path = Meaning.path path ∧
        Meaning.bytes iter.slice.val[iter.i].public_key.val = Meaning.bytes public_key.val) →
        core_rs.keys.own_key_loop iter' path public_key ⦃ r =>
        match r with
        | .Ok key => key ∈ iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) ∧
            Meaning.path key.path = Meaning.path path ∧
            Meaning.bytes key.public_key.val = Meaning.bytes public_key.val
        | .Err _ => ∀ key ∈ iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1),
            Meaning.path key.path = Meaning.path path →
            Meaning.bytes key.public_key.val ≠ Meaning.bytes public_key.val ⦄ := by
      intro n
      apply WP.spec_mono (own_key_loop_spec iter' path public_key)
      rw [next]
      rintro (key | e) h3
      · exact ⟨ List.mem_cons_of_mem _ h3.1, h3.2 ⟩
      · intro key hk hp hb
        rcases List.mem_cons.mp hk with rfl | hk
        · exact n ⟨ hp, hb ⟩
        · exact h3 key hk hp hb
    simp only
    step as ⟨ b, hb ⟩
    split
    · rename_i yes
      simp only [lift, Std.bind_ok]
      step as ⟨ b1, hb1 ⟩
      rw [Array.val_to_slice] at hb1
      split
      · rename_i yes1
        simp only [WP.spec_ok]
        exact ⟨ List.mem_cons_self, hb.mp yes, hb1.mp yes1 ⟩
      · rename_i no
        exact skip fun h => no (hb1.mpr h.2)
    · rename_i no
      exact skip fun h => no (hb.mpr h.1)
  · simp only [WP.spec_ok]
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
termination_by iter.slice.val.length - iter.i
decreasing_by all_goals simp_all; omega

@[step]
theorem own_key_spec (known : Slice core_rs.keys.WalletKey) (path : core_rs.derive.KeyPath)
    (public_key : Slice U8) :
    core_rs.keys.own_key known path public_key ⦃ r =>
      match r with
      | .Ok key => key ∈ known.val ∧ Meaning.path key.path = Meaning.path path ∧
          Meaning.bytes key.public_key.val = Meaning.bytes public_key.val
      | .Err _ => ∀ key ∈ known.val, Meaning.path key.path = Meaning.path path →
          Meaning.bytes key.public_key.val ≠ Meaning.bytes public_key.val ⦄ := by
  unfold core_rs.keys.own_key
  step as ⟨ iter, h1, h2 ⟩
  step as ⟨ r, h ⟩
  simpa [h1, h2] using h

/-! ## Whose script it is -/

theorem claims_are (w : core_rs.keys.Wallet) (m : Map) (type : Nat) :
    (Meaning.wallet w).claims m type = claimsIn (Meaning.bytes w.fingerprint.val) type m := rfl

theorem owner_unique {w : Spec.Wallet} {m : Map} {type : Nat} {script : List UInt8}
    {a b : Option Key} (ha : w.Owner m type script a) (hb : w.Owner m type script b) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · have := hb.2.2.1; rw [show w.claims m type = [] from ha] at this; simp at this
  · have := ha.2.2.1; rw [show w.claims m type = [] from hb] at this; simp at this
  · have h := ha.2.2.1.symm.trans hb.2.2.1
    simp only [List.cons.injEq, Pair.mk.injEq, true_and, and_true] at h
    obtain ⟨ a1, a2 ⟩ := a
    obtain ⟨ b1, b2 ⟩ := b
    obtain ⟨ rfl, h ⟩ := h
    have := derivation_unique ha.2.1 hb.2.1 h
    simp only at this
    rw [this]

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
  step with find_claim_spec map kind w.fingerprint m tail f h as ⟨ r, h1 ⟩
  rw [← claims_are] at h1
  rcases r with (_ | c) | e
  · question_mark; exact h1
  swap
  · question_mark
    rintro (_ | key) o
    · rw [show (Meaning.wallet w).claims m kind.val = [] from o] at h1; simp at h1
    · rw [o.2.2.1] at h1; simp at h1
  question_mark
  -- The claim is one for this wallet.
  have mine : (pair c).type = kind.val ∧
      (Meaning.bytes c.value.val).take 4 = Meaning.bytes w.fingerprint.val := by
    have : pair c ∈ (Meaning.wallet w).claims m kind.val := by rw [h1]; simp
    simp only [Spec.Wallet.claims, Map.fields, List.mem_filter, beq_iff_eq] at this
    exact ⟨ this.1.2, this.2 ⟩
  have known : ∀ key, (Meaning.wallet w).Owner m kind.val (Meaning.bytes script.val) key →
      ∃ k ∈ w.keys.val, key = some (Meaning.key k) ∧ (Meaning.path k.path).Bip84 ∧
        Meaning.bytes c.data.val = Meaning.bytes k.public_key.val ∧
        Meaning.bytes c.value.val =
          derivation (Meaning.bytes w.fingerprint.val) (Meaning.path k.path) ∧
        Meaning.bytes script.val = p2wpkh (Meaning.bytes k.public_key.val) := by
    rintro (_ | key) o
    · rw [show (Meaning.wallet w).claims m kind.val = [] from o] at h1; simp at h1
    · obtain ⟨ o1, o2, o3, o4 ⟩ := o
      obtain ⟨ k, hk, rfl ⟩ := List.mem_map.mp o1
      have same := h1.symm.trans o3
      simp only [pair, List.cons.injEq, Pair.mk.injEq, and_true] at same
      exact ⟨ k, hk, rfl, o2, same.2.1, same.2.2, o4 ⟩
  step as ⟨ r, h2 ⟩
  rw [mine.2] at h2
  rcases r with path | e
  swap
  · question_mark
    intro key o
    obtain ⟨ k, -, -, v, -, hv, - ⟩ := known key o
    exact h2 _ v four hv
  question_mark
  obtain ⟨ valid, h2 ⟩ := h2
  step as ⟨ r, h3 ⟩
  rcases r with key | e
  swap
  · question_mark
    intro key o
    obtain ⟨ k, hk, -, v, hd, hv, - ⟩ := known key o
    exact h3 k hk (derivation_unique v valid (hv.symm.trans h2)) hd.symm
  question_mark
  obtain ⟨ hk, same_path, same_key ⟩ := h3
  simp only [lift, Std.bind_ok]
  step as ⟨ s, h4 ⟩
  step as ⟨ r, h5 ⟩
  rw [Array.val_to_slice, h4, Array.val_to_slice] at h5
  split
  · rename_i yes
    simp only [WP.spec_ok]
    intro key' o
    obtain ⟨ k, -, -, v, hd, hv, hs ⟩ := known key' o
    rw [← hd, ← same_key] at hs
    exact h5.mp yes hs
  · rename_i no
    simp only [WP.spec_ok]
    refine ⟨ List.mem_map_of_mem hk, by rw [Meaning.key, same_path]; exact valid, ?_, ?_ ⟩
    · rw [h1]
      simp only [pair, Meaning.key, Meaning.wallet, same_path, same_key, ← h2]
      rw [show c.kind.val = kind.val from mine.1]
    · by_contra n; exact no (h5.mpr n)

/-- The path that the file gives for this wallet, whether or not the claim is true. -/
@[step]
theorem claimed_path_spec (map : Slice U8) (kind : U64) (fingerprint : Array U8 4#usize) (m : Map)
    (tail : List UInt8) (f : m.Fits) (h : Meaning.bytes map.val = m.bytes ++ tail) :
    core_rs.keys.claimed_path map kind fingerprint ⦃ r =>
      let claims := claimsIn (Meaning.bytes fingerprint.val) kind.val m
      match r with
      | .Ok none => claims = []
      | .Ok (some path) => (Meaning.path path).Bip84 ∧ ∃ key, claims =
          [{ type := kind.val, data := key,
             value := derivation (Meaning.bytes fingerprint.val) (Meaning.path path) }]
      | .Err _ => claims ≠ [] ∧ ∀ (path : Spec.KeyPath) key, path.Bip84 → claims ≠
          [{ type := kind.val, data := key,
             value := derivation (Meaning.bytes fingerprint.val) path }] ⦄ := by
  unfold core_rs.keys.claimed_path
  have four : (Meaning.bytes fingerprint.val).length = 4 := by simp [bytes_length]
  step with find_claim_spec map kind fingerprint m tail f h as ⟨ r, h1 ⟩
  rcases r with (_ | c) | e
  · question_mark; exact h1
  swap
  · question_mark
    exact ⟨ fun e => by simp [e] at h1, fun _ _ _ e => by simp [e] at h1 ⟩
  question_mark
  have mine : (pair c).type = kind.val ∧
      (Meaning.bytes c.value.val).take 4 = Meaning.bytes fingerprint.val := by
    have : pair c ∈ claimsIn (Meaning.bytes fingerprint.val) kind.val m := by rw [h1]; simp
    simp only [claimsIn, Map.fields, List.mem_filter, beq_iff_eq] at this
    exact ⟨ this.1.2, this.2 ⟩
  step as ⟨ r, h2 ⟩
  rw [mine.2] at h2
  rcases r with path | e
  · question_mark
    refine ⟨ h2.1, Meaning.bytes c.data.val, ?_ ⟩
    rw [h1, ← h2.2, ← mine.1]; rfl
  · question_mark
    refine ⟨ by simp [h1], fun path key v e => h2 path v four ?_ ⟩
    have same := h1.symm.trans e
    simp only [pair, List.cons.injEq, Pair.mk.injEq, and_true] at same
    exact same.2.2

end Proofs
