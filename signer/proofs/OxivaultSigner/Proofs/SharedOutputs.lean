import OxivaultSigner.Proofs.SharedDestination
import OxivaultSigner.Proofs.SharedClaim

/-! # Totals and saved output keys -/

open Aeneas Aeneas.Std Result core_rs shared_review
open core.result.Result (Ok Err)
open Spec Spec.Shared Meaning.Shared

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}
variable {file : psbt.Psbt} {p : Psbt} {t : Spec.Transaction}
    {wallet : shared_wallet.SharedWallet} {master : Bip32.PrivateKey} {w : Spec.Shared.Wallet}
    {s : Signer} {b : Branches} {limit : change.ChangeLimit} {used : List Spec.KeyPath}

def Saved (limit : change.ChangeLimit) (outputs : List Spec.Output) (ds : List Destination)
    (slots : List keys.WalletKey) :=
  List.Forall₂ (fun (o, d) k => Displays limit k o d) (outputs.zip ds) slots

def OutputRows (wallet : shared_wallet.SharedWallet) (w : Spec.Shared.Wallet) (s : Signer)
    (used : List Spec.KeyPath) (p : Psbt) (t : Spec.Transaction) (start : Nat) :=
  List.Forall₂ (fun (m, o) d => DestinationOf w wallet.own.val wallet.account.val s used m o d)
    ((p.outputs.zip t.outputs).drop start)

private theorem outputs_loop (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (h : IsFile file p t) (k : Knows limit used)
    (iter : core.ops.range.Range Usize) (space : Slice keys.WalletKey) (sum others ours paid : U64) (payment own : Bool)
    (before : List (Nat × Spec.Destination)) (found : Found paid.val payment own before)
    (h_end : iter.end.val = t.outputs.length)
    (size : space.val.length = t.outputs.length) (small : sum.val ≤ maxMoney)
    (part : others.val + ours.val ≤ sum.val) (less : paid.val ≤ others.val) :
    review_outputs_loop inst iter c file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs
      b limit space sum others ours paid payment own ⦃ r after =>
      let outputs := t.outputs.drop iter.start.val
      after.val.length = t.outputs.length ∧
      (after.val.take iter.start.val = space.val.take iter.start.val) ∧
      match r with
      | Ok totals => ∃ ds, OutputRows wallet w s used p t iter.start.val ds ∧
          Saved limit outputs ds (after.val.drop iter.start.val) ∧
          totals.all.val = sum.val + total outputs ∧
          totals.to_others.val = others.val + totalTo Destination.isOther outputs ds ∧
          totals.to_ourselves.val = ours.val + totalTo Destination.isOwn outputs ds ∧
          Found totals.payments.val totals.has_payment totals.has_own
            (before ++ (outputs.map Spec.Output.amount).zip ds)
      | Err _ => ∀ ds, OutputRows wallet w s used p t iter.start.val ds → maxMoney < sum.val + total outputs ⦄ := by
  unfold review_outputs_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · have hi : iter.start.val < t.outputs.length := by omega
    have hp : iter.start.val < p.outputs.length := by rw [h.valid.outputMaps]; exact hi
    have rows := zip_drop (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem hi)
    obtain ⟨r, check, output⟩ := comes_back (checked_output_sound laws bound named cache h k iter.start
      (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem hi))
    simp only
    erw [check]
    rcases r with ⟨key, value, pays⟩ | e
    swap
    · question_mark
      refine ⟨size, rfl, ?_⟩
      intro ds okRows
      rw [OutputRows, rows] at okRows
      cases okRows with
      | cons hd _ =>
        have yes := output_complete laws bound named cache h k iter.start
          (List.getElem?_eq_getElem hp) (List.getElem?_eq_getElem hi) hd
        simp [check] at yes
    question_mark
    obtain ⟨d, amount, rfl, goes, display⟩ := output
    step as ⟨_, back, _, set⟩
    have update : (back key).val = space.val.set iter.start.val key := by rw [set]; simp
    have prev : (back key).val.take iter.start.val = space.val.take iter.start.val := by
      rw [update, List.take_set_of_le (by omega)]
    have len : (back key).val.length = t.outputs.length := by rw [update, List.length_set, size]
    step with add_spec sum value small as ⟨r, h2⟩
    rcases r with sum' | e
    swap
    · question_mark
      refine ⟨len, prev, ?_⟩
      intro ds _
      rw [List.drop_eq_getElem_cons hi, total_cons]; omega
    question_mark
    have max : maxMoney = 2100000000000000 := rfl
    have next : ∀ (others1 ours1 paid1 : U64) (payment1 own1 : Bool),
        others1.val = others.val + (if d.isOther then
          t.outputs[iter.start.val].amount else 0) →
        ours1.val = ours.val + (if d.isOwn then
          t.outputs[iter.start.val].amount else 0) →
        others1.val + ours1.val ≤ sum'.val → paid1.val ≤ others1.val →
        Found paid1.val payment1 own1
          (before ++ [(t.outputs[iter.start.val].amount, d)]) →
        review_outputs_loop inst iter' c file.head file.transaction.version
          file.transaction.input_count file.transaction.inputs file.transaction.output_count
          file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs
          b limit (back key) sum' others1 ours1 paid1 payment1 own1 ⦃ r after =>
          let outputs := t.outputs.drop iter.start.val
          after.val.length = t.outputs.length ∧
          (after.val.take iter.start.val = space.val.take iter.start.val) ∧
          match r with
          | Ok totals => ∃ ds, OutputRows wallet w s used p t iter.start.val ds ∧
              Saved limit outputs ds (after.val.drop iter.start.val) ∧
              totals.all.val = sum.val + total outputs ∧
              totals.to_others.val = others.val + totalTo Destination.isOther outputs ds ∧
              totals.to_ourselves.val = ours.val + totalTo Destination.isOwn outputs ds ∧
              Found totals.payments.val totals.has_payment totals.has_own
                (before ++ (outputs.map Spec.Output.amount).zip ds)
          | Err _ => ∀ ds, OutputRows wallet w s used p t iter.start.val ds → maxMoney < sum.val + total outputs ⦄ := by
      intro others1 ours1 paid1 payment1 own1 ho1 ho2 part1 less1 found1
      apply WP.spec_mono (outputs_loop laws bound named cache h k iter' (back key) sum' others1 ours1
        paid1 payment1 own1 _ found1 (by rw [he, h_end]) len h2.2 part1 less1)
      rw [hs]
      rintro ⟨r, after⟩ ⟨len', pref, rest⟩
      refine ⟨len', ?_, ?_⟩
      · have e := congrArg (List.take iter.start.val) pref
        simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ _), prev] using e
      rcases r with totals | e
      swap
      · intro ds okRows
        rw [OutputRows, rows] at okRows
        cases okRows with
        | cons _ tl =>
          have := rest _ tl
          rw [List.drop_eq_getElem_cons hi, total_cons]; omega
      obtain ⟨ds, g, saved, a, b, c, found'⟩ := rest
      simp only [OutputRows, rows, List.drop_eq_getElem_cons hi]
      refine ⟨d :: ds, .cons goes g, ?_, ?_, ?_, ?_, by simpa only [List.append_assoc,
        List.singleton_append, List.map_cons, List.zip_cons_cons] using found'⟩
      · have atKey := congrArg (fun l => l[iter.start.val]?) pref
        simp only [List.getElem?_take_of_lt (Nat.lt_succ_self _), update,
          List.getElem?_set_self (by omega : iter.start.val < space.val.length)] at atKey
        have eq := List.drop_eq_getElem_cons (by omega : iter.start.val < after.val.length)
        rw [List.getElem?_eq_getElem (by omega)] at atKey
        rw [Saved, eq, Option.some.inj atKey, List.zip_cons_cons]
        exact .cons display saved
      · rw [total_cons, a]; omega
      · rw [totalTo_cons, b, ho1]; omega
      · rw [totalTo_cons, c, ho2]; omega
    have h2 := h2.1
    have found1 := found.next t.outputs[iter.start.val].amount d
    cases d <;> simp only [category] at *
    · exact next others ours paid payment own (by simp [Spec.Destination.isOther])
        (by simp [Spec.Destination.isOwn]) (by omega) less (by simpa using found1)
    · step as ⟨ ours1, hb ⟩
      exact next others ours1 paid payment true (by simp [Spec.Destination.isOther])
        (by rw [hb, amount]; simp [Spec.Destination.isOwn]) (by omega) less (by simpa using found1)
    · step as ⟨ others1, hb ⟩
      step as ⟨ paid1, hc ⟩
      exact next others1 ours paid1 true own (by rw [hb, amount]; simp [Spec.Destination.isOther])
        (by simp [Spec.Destination.isOwn]) (by omega) (by omega)
        (by rw [hc, amount]; simpa using found1)
    · step as ⟨ others1, hb ⟩
      exact next others1 ours paid payment own (by rw [hb, amount]; simp [Spec.Destination.isOther])
        (by simp [Spec.Destination.isOwn]) (by omega) (by omega) (by simpa using found1)
  · have none : t.outputs.drop iter.start.val = [] := List.drop_eq_nil_of_le (by omega)
    have empty : (p.outputs.zip t.outputs).drop iter.start.val = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    simp only [OutputRows, empty, none, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨size, trivial, [], .nil, by simp [Saved, List.drop_eq_nil_of_le (by omega : space.val.length ≤ iter.start.val)],
      by simp [total], by simp [total, totalTo], by simp [total, totalTo], by simpa using found⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega



theorem outputs_sound (laws : Meaning.CurveLaws inst c) (bound : Bound wallet master w)
    (named : w.signers[wallet.own.val]? = some s) (cache : Cached inst c b wallet s)
    (h : IsFile file p t) (k : Knows limit used) (space : Slice keys.WalletKey)
    (size : space.val.length = t.outputs.length) :
    review_outputs inst c file b limit space ⦃ r after =>
      after.val.length = t.outputs.length ∧ match r with
      | Ok totals => ∃ ds, OutputRows wallet w s used p t 0 ds ∧
          Saved limit t.outputs ds after.val ∧
          totals.all.val = total t.outputs ∧
          totals.to_others.val = totalTo Destination.isOther t.outputs ds ∧
          totals.to_ourselves.val = totalTo Destination.isOwn t.outputs ds ∧
          Found totals.payments.val totals.has_payment totals.has_own
            ((t.outputs.map Spec.Output.amount).zip ds)
      | Err _ => ∀ ds, OutputRows wallet w s used p t 0 ds → maxMoney < total t.outputs ⦄ := by
  unfold review_outputs
  simpa using outputs_loop laws bound named cache h k ⟨0#usize, space.len⟩ space
    0#u64 0#u64 0#u64 0#u64 false false [] ⟨by simp [paymentsToOthers], by simp, by simp⟩
    size size (by simp [maxMoney]) (by simp) (by simp)

end Proofs.Shared
