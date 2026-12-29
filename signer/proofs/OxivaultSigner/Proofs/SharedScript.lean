import OxivaultSigner.Proofs.SharedSort
import OxivaultSigner.Meaning.Shared

/-! # Building the script from the derived public keys -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs shared_script
open Spec.Shared Meaning.Shared

namespace Proofs.Shared

private def pushes (keys : List PointBytes) :=
  keys.flatMap fun k => (33#u8) :: k.val

private theorem put_key (l : List U8) (j : Nat) (k : PointBytes)
    (room : j + 34 ≤ l.length) :
    (((l.set j 33#u8).setSlice! (j+1) k.val).take (j + 34)) =
      l.take j ++ (33#u8 :: k.val) := by
  have size : k.val.length = 33 := by simp
  simp only [List.setSlice!, List.length_set]
  rw [min_eq_left (by omega), List.take_length, take_set_succ _ _ _ (by omega),
    List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp)]
  simp

private theorem make_loop (it : core.ops.range.Range Usize) (keys : Points)
    (a : Array U8 173#usize) (j : Usize) (first : U8)
    (le : it.start.val ≤ it.end.val) (few : it.end.val ≤ 5)
    (pos : j.val = 1 + 34 * it.start.val)
    (written : a.val.take j.val = first :: pushes (keys.val.take it.start.val)) :
    make_script_loop it keys a j ⦃ out n =>
      n.val = 1 + 34 * it.end.val ∧
      out.val.take n.val = first :: pushes (keys.val.take it.end.val) ⦄ := by
  unfold make_script_loop
  step as ⟨ o, next, h ⟩
  rcases h with ⟨ more, rfl, hs, he ⟩ | ⟨ done, rfl ⟩
  · simp only
    step as ⟨ key, hk ⟩
    step as ⟨ updated, hu ⟩
    step as ⟨ start, hstart ⟩
    step as ⟨ stop, hstop ⟩
    step as ⟨ part, back, hp, _, hb ⟩
    simp only [lift, Std.bind_ok]
    rw [Derive.copy_whole _ _ _ (by scalar_tac)]
    simp only [Std.bind_ok, he.symm]
    refine make_loop next keys _ stop first (by rw [he]; omega) (by rw [he]; omega) (by omega) ?_
    rw [hb, Array.val_to_slice, hu, Array.set_val_eq, KEY_PUSH, hstart, hstop, put_key _ _ _ (by simp; omega),
      written, hs, List.take_succ_eq_append_getElem (by simp; omega), ← hk]
    simp [pushes]
  · have eq : it.start = it.end := UScalar.eq_of_val_eq (by omega)
    simp only [WP.spec_ok, WP.uncurry'_pair, ← eq]
    exact ⟨pos, written⟩
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega

theorem make_spec (m : U8) (n : Usize) (a : Points) (own : PointBytes)
    (small : m.val ≤ 5) (few : n.val ≤ 5) :
    make_script m n a own ⦃ script =>
      script.length.val ≤ 173 ∧ script.own_key = own ∧
      Meaning.bytes (script.bytes.val.take script.length.val) =
        UInt8.ofNat (0x50 + m.val) ::
        ((a.val.take n.val).map encoding).flatMap (fun key => 0x21 :: key) ++
        [UInt8.ofNat (0x50 + n.val), 0xae] ⦄ := by
  unfold make_script
  simp only [OP_1_MINUS_ONE, OP_CHECKMULTISIG]
  step as ⟨ first, hfirst ⟩
  step as ⟨ start, hstart ⟩
  step with make_loop ⟨0#usize, n⟩ a start 1#usize first (by simp) few (by simp)
    (by rw [hstart, Array.set_val_eq]
        exact take_set_succ _ 0 _ (by rw [Array.length_eq]; exact Nat.zero_lt_succ 172))
    as ⟨ out, j, pos, hw ⟩
  step as ⟨ count, hc ⟩
  step as ⟨ last, hl ⟩
  step as ⟨ b, hb ⟩
  step as ⟨ k, hk ⟩
  step as ⟨ done, hd ⟩
  step as ⟨ len, he ⟩
  have countEq : count.val = n.val := by rw [hc]; scalar_tac
  have startByte : Meaning.byte first = UInt8.ofNat (80 + m.val) := by
    rw [← UInt8.toNat_inj, byte_toNat, UInt8.toNat_ofNat']; omega
  have endByte : Meaning.byte last = UInt8.ofNat (80 + n.val) := by
    rw [← UInt8.toNat_inj, byte_toNat, UInt8.toNat_ofNat']; omega
  refine ⟨by omega, ?_⟩
  rw [hd, hb, Array.set_val_eq, Array.set_val_eq, show len.val = k.val+1 by omega,
    take_set_succ _ _ _ (by simp; omega), hk, take_set_succ _ _ _ (by simp; omega), hw]
  simp only [Meaning.bytes, pushes, List.map_append, List.map_cons, List.map_nil,
    List.cons_append, List.append_assoc, List.nil_append, startByte, endByte, List.map_flatMap,
    List.flatMap_map]
  rfl

private theorem past_of {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (i : Nat) :
    ∃ rest, (xs.take i).mapM f = some (ys.take i) ∧ ys = ys.take i ++ rest := by
  induction xs generalizing ys i with
  | nil =>
    simp at h
    subst ys
    simp
  | cons a l ih =>
    cases i with
    | zero => exact ⟨ys, by simp, rfl⟩
    | succ i =>
      rw [List.mapM_cons] at h
      cases ha : f a <;> cases hl : l.mapM f <;> simp [ha, hl] at h
      subst ys
      obtain ⟨rest, eq, tail⟩ := ih hl i
      exact ⟨rest, by simp [List.mapM_cons, ha, eq], by simpa only [List.take_succ_cons, List.cons_append, List.cons.injEq, true_and] using tail⟩

private def children (index : U32) (l : List descriptor.ExtendedPublicKey) :=
  l.mapM fun key => ckdPub (publicChild key) index.val

private def Built (own m : Nat) (all : Option (List PublicChild)) :
    core.result.Result WitnessScript refusal.Refusal → Prop
  | Ok script => ∃ cs, all = some cs ∧ (cs.map (·.point)).Nodup ∧
      (cs.map (·.point))[own]? = some (Meaning.bytes script.own_key.val) ∧
      script.length.val ≤ 173 ∧ Meaning.bytes (script.bytes.val.take script.length.val) =
        sortedScript m (cs.map (·.point))
  | Err _ => ∀ cs, all = some cs → ¬ (cs.map (·.point)).Nodup

variable {C : Type} {inst : curve.Curve C} {c : C}

set_option maxHeartbeats 1000000 in
private theorem sorted_loop (laws : Meaning.CurveLaws inst c)
    (it : core.ops.range.Range Usize) (branch : Slice descriptor.ExtendedPublicKey)
    (own : Usize) (m : U8) (idx : U32) (a : Points) (key : PointBytes)
    (last : it.end.val = branch.val.length) (le : it.start.val ≤ it.end.val)
    (few : branch.val.length ≤ 5) (small : m.val ≤ 5) (inside : own.val < branch.val.length)
    (past : List PublicChild) (derived : children idx (branch.val.take it.start.val) = some past)
    (ordered : (a.val.take it.start.val).Pairwise smaller)
    (perm : ((a.val.take it.start.val).map encoding).Perm (past.map (·.point)))
    (saved : own.val < it.start.val → (past.map (·.point))[own.val]? = some (Meaning.bytes key.val)) :
    sorted_children_loop inst it c branch own m idx a key ⦃ r =>
      Built own.val m.val (children idx branch.val) r ⦄ := by
  have plen : past.length = it.start.val := by
    have eq := perm.length_eq
    simp only [List.length_map, List.length_take, Array.length_eq] at eq
    scalar_tac
  unfold sorted_children_loop
  step as ⟨o, next, h⟩
  rcases h with ⟨more, rfl, hs, he⟩ | ⟨done, rfl⟩
  · have lt : it.start.val < branch.val.length := by omega
    step as ⟨ parent, hp ⟩
    step with public_child_spec laws parent idx as ⟨r, child⟩
    have extend : children idx (branch.val.take (it.start.val+1)) =
        (ckdPub (publicChild parent) idx.val).map (fun k => past ++ [k]) := by
      unfold children at derived ⊢
      rw [List.take_succ_eq_append_getElem lt, ← hp, List.mapM_append, derived, List.mapM_cons]
      cases ckdPub (publicChild parent) idx.val <;> rfl
    rcases r with k | e
    swap
    · question_mark
      intro cs all
      have eq := (past_of all (it.start.val+1)).choose_spec.1
      rw [child] at extend
      exact nomatch (extend.symm.trans eq)
    question_mark
    rw [child, Option.map_some] at extend
    have choose : (if it.start = own then ok k.point else ok key) =
        ok (if it.start = own then k.point else key) := by split <;> rfl
    rw [choose, Std.bind_ok]
    step with insert_spec a it.start k.point (by omega) ordered as ⟨r, out, inserted⟩
    rcases r with _ | e
    · question_mark
      obtain ⟨sorted, placed, _⟩ := inserted
      refine sorted_loop laws next branch own m idx out _ (by rw [he, last])
        (by rw [he]; omega) few small inside (past ++ [publicChild k])
        (by rw [hs]; exact extend) (by rw [hs]; exact sorted) ?_ ?_
      · rw [hs, List.map_append]
        exact (placed.map encoding).trans ((perm.cons (encoding k.point)).trans (List.perm_append_comm (l₁ := [encoding k.point]) (l₂ := past.map PublicChild.point)))
      · intro before
        rw [List.map_append]
        split
        · rename_i eq
          rw [← eq, List.getElem?_append_right (by simp [plen])]
          simp [plen, publicChild]
        · rename_i ne
          have lt : own.val < it.start.val := by
            have := mt (UScalar.eq_equiv it.start own).mpr ne
            omega
          rw [List.getElem?_append_left (by simpa using (show own.val < past.length by omega))]
          exact saved lt
    · question_mark
      intro cs all nodup
      have eq := (past_of all (it.start.val+1)).choose_spec.1
      have same : cs.take (it.start.val+1) = past ++ [publicChild k] :=
        Option.some.inj (eq.symm.trans extend)
      have sub := nodup.sublist ((List.take_sublist (it.start.val+1) cs).map PublicChild.point)
      rw [same, List.map_append] at sub
      exact (List.nodup_append.mp sub).2.2 _ (perm.mem_iff.mp inserted) _ List.mem_cons_self rfl
  · have eq : it.start.val = branch.val.length := by omega
    simp only
    step with make_spec m (Slice.len branch) a key small few as ⟨script, bound, ownKey, content⟩
    rw [eq, List.take_length] at derived
    have len : (past.map (·.point)).length = branch.val.length := by simp [plen, eq]
    have unique : (past.map (·.point)).Nodup := by
      apply perm.nodup_iff.mp
      rw [List.Nodup, List.pairwise_map]
      exact ordered.imp (fun lt same => Nat.ne_of_lt lt (congrArg Spec.ofBigEndian same))
    refine ⟨past, derived, unique, by rw [ownKey]; exact saved (by omega), bound, ?_⟩
    rw [sortedScript, ← sorted_eq _ _ ordered perm, len, eq]
    exact content
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega

private theorem sorted_spec (laws : Meaning.CurveLaws inst c)
    (branch : Slice descriptor.ExtendedPublicKey) (own : Usize) (m : U8) (idx : U32)
    (few : branch.val.length ≤ 5) (small : m.val ≤ 5) (inside : own.val < branch.val.length) :
    sorted_children inst c branch own m idx ⦃ r =>
      Built own.val m.val (children idx branch.val) r ⦄ := by
  unfold sorted_children
  exact sorted_loop laws ⟨0#usize, branch.len⟩ branch own m idx _ _ rfl (by simp)
    few small inside [] (by simp [children]) (by simp) (by simp) (by simp)

private def atBranch (change : Bool) (s : descriptor.DescriptorSigner) :=
  ckdPub (publicChild s.key) (if change then 1 else 0)

private abbrev Branch := Array descriptor.ExtendedPublicKey 5#usize

private theorem branch_loop (laws : Meaning.CurveLaws inst c)
    (it : core.ops.range.Range Usize) (signers : Slice descriptor.DescriptorSigner)
    (change : Bool) (a : Branch) (last : it.end.val = signers.val.length)
    (le : it.start.val ≤ it.end.val) (few : signers.val.length ≤ 5)
    (before : (signers.val.take it.start.val).mapM (atBranch change) =
      some ((a.val.take it.start.val).map publicChild)) :
    derive_branch_loop inst it c signers change a ⦃ r => match r with
      | Ok branch => signers.val.mapM (atBranch change) =
          some ((branch.val.take signers.val.length).map publicChild)
      | Err _ => signers.val.mapM (atBranch change) = none ⦄ := by
  unfold derive_branch_loop
  step as ⟨o, next, h⟩
  rcases h with ⟨more, rfl, hs, he⟩ | ⟨done, rfl⟩
  · have lt : it.start.val < signers.val.length := by omega
    step as ⟨ s, named ⟩
    simp only [lift, Std.bind_ok]
    step with public_child_spec laws s.key (UScalar.cast_fromBool .U32 change) as ⟨r, child⟩
    have branch : (UScalar.cast_fromBool .U32 change).val = if change then 1 else 0 := by
      cases change <;> rfl
    rw [branch] at child
    have prefixEq : (signers.val.take (it.start.val + 1)).mapM (atBranch change) =
        (atBranch change s).map (fun k => (a.val.take it.start.val).map publicChild ++ [k]) := by
      rw [List.take_succ_eq_append_getElem lt, ← named, List.mapM_append, before, List.mapM_cons]
      cases atBranch change s <;> rfl
    unfold atBranch at prefixEq
    rcases r with key | e
    · question_mark
      step as ⟨out, updated⟩
      apply branch_loop laws next signers change out (by rw [he, last]) (by rw [he]; omega) few
      rw [hs, updated, Array.set_val_eq, take_set_succ _ _ _ (by simp; omega), List.map_append]
      rw [child] at prefixEq
      exact prefixEq
    · question_mark
      rw [child] at prefixEq
      cases all : signers.val.mapM (atBranch change) with
      | none => rfl
      | some cs =>
        have atPrefix := (past_of all (it.start.val+1)).choose_spec.1
        exact nomatch (prefixEq.symm.trans atPrefix)
  · have e : it.start.val = signers.val.length := by omega
    rw [e, List.take_length] at before
    simpa using before
termination_by it.end.val - it.start.val
decreasing_by rw [he, hs]; omega

private def branchOf (change : Bool) (s : Signer) :=
  ckdPub ⟨s.key.point, s.key.chain⟩ (if change then 1 else 0)

private theorem map_congr {α β γ : Type} {xs : List α} {ys : List β}
    (f : α → Option γ) (g : β → Option γ) (len : xs.length = ys.length)
    (each : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → f x = g y) :
    xs.mapM f = ys.mapM g := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      rw [List.mapM_cons, List.mapM_cons, each 0 x y rfl rfl,
        ih (ys := ys) (by simpa using len) (fun i => each (i+1))]

private theorem branch_spec (laws : Meaning.CurveLaws inst c)
    (wallet : shared_wallet.SharedWallet) (w : Wallet) (h : Represents wallet.descriptor w)
    (change : Bool) :
    SharedWallet.branch inst wallet c change ⦃ r => match r with
      | Ok branch => w.signers.mapM (branchOf change) =
          some ((branch.val.take w.signers.length).map publicChild)
      | Err _ => w.signers.mapM (branchOf change) = none ⦄ := by
  have few := h.valid.2.2.1
  have count := h.count
  unfold SharedWallet.branch derive_branch
  step as ⟨signers, hs⟩
  have keys : signers.val = wallet.descriptor.signers.val.take w.signers.length := by
    simp [hs, Array.val_to_slice, List.slice, count]
  have len : signers.val.length = w.signers.length := by simp [keys, min_eq_left few]
  have eq : signers.val.mapM (atBranch change) = w.signers.mapM (branchOf change) := by
    apply map_congr _ _ len
    intro i k s hk named
    have lt := (List.getElem?_eq_some_iff.mp named).choose
    let j : Usize := UScalar.ofNatCore i (by scalar_tac)
    have e : j.val = i := by simp [j]
    obtain ⟨stored, _, _, atKey, _, pt, chain, _⟩ := h.entry j _ (by rw [e]; exact named)
    rw [e] at atKey
    simp only [keys, List.getElem?_take, lt, ite_true, atKey, Option.some.injEq] at hk
    subst k
    simp only [atBranch, branchOf, publicChild, pt, chain]
  apply WP.spec_mono (branch_loop laws ⟨0#usize, signers.len⟩ signers change _ rfl
    (by simp) (by omega) (by simp))
  rintro (_ | _) hr <;> rw [eq, len] at hr <;> exact hr

theorem branch_returns (laws : Meaning.CurveLaws inst c)
    (wallet : shared_wallet.SharedWallet) (w : Wallet) (h : Represents wallet.descriptor w)
    (change : Bool) : ∃ r, SharedWallet.branch inst wallet c change = ok r := by
  obtain ⟨r, call, _⟩ := comes_back (branch_spec laws wallet w h change)
  exact ⟨r, call⟩

private theorem twice (ss : List Signer) (change : Bool) (idx : Nat) :
    (ss.mapM fun s => childAt s.key change idx) =
      (ss.mapM (branchOf change)).bind (fun ks => ks.mapM (fun k => ckdPub k idx)) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.mapM_cons, List.mapM_cons, ih]
    have h : childAt s.key change idx = (branchOf change s).bind (fun k => ckdPub k idx) := rfl
    rw [h]
    cases branchOf change s <;> cases ss.mapM (branchOf change) <;>
      simp [List.mapM_cons]

private theorem at_child {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) (i : Nat) (x : α) (atIndex : xs[i]? = some x) :
    f x = ys[i]? := by
  induction xs generalizing ys i with
  | nil => simp at atIndex
  | cons a l ih =>
    rw [List.mapM_cons] at h
    cases ha : f a <;> cases hl : l.mapM f <;> simp [ha, hl] at h
    subst ys
    cases i with
    | zero => cases Option.some.inj atIndex; exact ha
    | succ n => exact ih hl n atIndex

/-- The branch is cached in descriptor order. Only the indexed children are sorted. -/
theorem witness_spec (laws : Meaning.CurveLaws inst c)
    (wallet : shared_wallet.SharedWallet) (m : Spec.Bip32.PrivateKey) (w : Wallet)
    (h : Bound wallet m w) (change : Bool) (idx : U32) :
    SharedWallet.witness_script inst wallet c change idx ⦃ r => match r with
      | Ok script => script.length.val ≤ 173 ∧
          witnessScript w change idx.val =
            some (Meaning.bytes (script.bytes.val.take script.length.val)) ∧
          ∃ signer child, w.signers[wallet.own.val]? = some signer ∧
            childAt signer.key change idx.val = some child ∧ child.point = Meaning.bytes script.own_key.val
      | Err _ => witnessScript w change idx.val = none ⦄ := by
  have count := h.list.count
  have required := h.list.required
  have few := h.list.valid.2.2.1
  have small := h.list.valid.2.1
  obtain ⟨_, signer, _, _, named, _⟩ := h.own
  have inside := (List.getElem?_eq_some_iff.mp named).choose
  unfold SharedWallet.witness_script
  step with branch_spec laws wallet w h.list change as ⟨r, derived⟩
  rcases r with branch | e
  swap
  · question_mark
    simp only [witnessScript, twice, derived, Option.bind_none, Option.bind_eq_bind]
  question_mark
  simp only [SharedWallet.witness, shared_wallet.SharedWallet.threshold,
    descriptor.Descriptor.threshold, Std.bind_ok]
  step as ⟨sl, hs⟩
  have vals : sl.val = branch.val.take w.signers.length := by
    simp [hs, Array.val_to_slice, List.slice, count]
  have len : sl.val.length = w.signers.length := by simp [vals, min_eq_left few]
  have eq : (w.signers.mapM fun s => childAt s.key change idx.val) = children idx sl.val := by
    rw [twice, derived, Option.bind_some, vals, List.mapM_map]
    rfl
  step with sorted_spec laws sl wallet.own wallet.descriptor.required idx
    (by omega) (by omega) (by omega) as ⟨r, built⟩
  rcases r with script | e
  · obtain ⟨cs, keys, unique, own, bound, bytes⟩ := built
    have atIndex := at_child (eq.trans keys) _ _ named
    rw [List.getElem?_map] at own
    obtain ⟨child, get, same⟩ := Option.map_eq_some_iff.mp own
    refine ⟨bound, ?_, signer, child, named, atIndex.trans get, same⟩
    simp only [witnessScript, eq, keys, Option.bind_eq_bind, Option.bind_some, unique,
      ite_true, bytes, required]
  · simp only [witnessScript, eq, Option.bind_eq_bind]
    cases keys : children idx sl.val with
    | none => rfl
    | some cs => simp only [Option.bind_some, ite_eq_right (built cs keys)]

theorem script_spec (laws : Meaning.CurveLaws inst c)
    (wallet : shared_wallet.SharedWallet) (m : Spec.Bip32.PrivateKey) (w : Wallet)
    (h : Bound wallet m w) (change : Bool) (idx : U32) :
    SharedWallet.witness_script inst wallet c change idx ⦃ r => match r with
      | Ok script => ∃ b program, WitnessScript.impl.bytes script = ok b ∧
          witnessScript w change idx.val = some (Meaning.bytes b.val) ∧
          WitnessScript.program script = ok program ∧
          Meaning.bytes program.val = Spec.Shared.program (Meaning.bytes b.val) ∧
          ∃ signer child, w.signers[wallet.own.val]? = some signer ∧
            childAt signer.key change idx.val = some child ∧
            child.point = Meaning.bytes script.own_key.val
      | Err _ => witnessScript w change idx.val = none ⦄ := by
  apply WP.spec_mono (witness_spec laws wallet m w h change idx)
  rintro (script | e) result
  · obtain ⟨bound, meaning, own⟩ := result
    obtain ⟨program, made, programEq⟩ := comes_back (witness_program_spec script bound)
    have bytes : WitnessScript.impl.bytes script ⦃ b =>
        b.val = script.bytes.val.take script.length.val ⦄ := by
      unfold WitnessScript.impl.bytes
      step as ⟨b, hb⟩
      simp [hb, List.slice, Array.val_to_slice]
    obtain ⟨b, returned, same⟩ := comes_back bytes
    exact ⟨b, program, returned, by rw [same]; exact meaning, made, by rw [same]; exact programEq, own⟩
  · exact result

theorem address_shared_spec (laws : Meaning.CurveLaws inst c)
    (wallet : shared_wallet.SharedWallet) (m : Spec.Bip32.PrivateKey) (w : Wallet)
    (h : Bound wallet m w) (idx : U32) :
    SharedWallet.receiving_address inst wallet c idx ⦃ r => match r with
      | Ok address => ∃ script text, witnessScript w false idx.val = some script ∧
          Meaning.Reads address text ∧ Spec.IsAddress (program script) text
      | Err _ => witnessScript w false idx.val = none ⦄ := by
  unfold SharedWallet.receiving_address
  step with witness_spec laws wallet m w h false idx as ⟨r, script⟩
  rcases r with s | e
  swap
  · question_mark
    exact script
  question_mark
  obtain ⟨bound, scriptEq, _⟩ := script
  step with witness_program_spec s bound as ⟨out, eq⟩
  simp only [lift, Std.bind_ok]
  apply WP.spec_mono (address_spec out.to_slice)
  rw [Array.val_to_slice, eq]
  rintro (t | e) result
  · obtain ⟨text, address, holds⟩ := result
    exact ⟨_, text, scriptEq, comes_back (as_bytes_spec _ _ holds), address⟩
  · let digest := Spec.sha256 (Meaning.bytes (s.bytes.val.take s.length.val))
    have len : digest.length = 32 := sha256_length _
    exact False.elim (result (Spec.segwitAddress 0 digest) (Or.inr (Or.inr
      ⟨0, digest, by simp [Spec.ValidProgram, len], by rw [Spec.witnessScript, len]; rfl, rfl⟩)))

end Proofs.Shared
