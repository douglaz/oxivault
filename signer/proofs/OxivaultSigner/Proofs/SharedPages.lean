import OxivaultSigner.Proofs.SharedTopic
import OxivaultSigner.Proofs.Session

/-! # Shared payment topics, their count and the page at each position -/

open Aeneas Aeneas.Std Result core_rs.shared_review
open core.result.Result (Ok Err)
namespace Proofs.Shared
open Spec Pages

def warning (w : Spec.Shared.Wallet) : Page :=
  ⟨ascii "Shared wallet", [decimal w.required ++ ascii " of " ++ decimal w.signers.length,
    ascii "This device adds", ascii "one signature.", ascii "Other signatures",
    ascii "are not checked."]⟩

def outputTopic (count : Nat) (output : (Nat × Destination) × Nat) : Topic :=
  ⟨ outputTitle (output.2 + 1) count output.1.2, amountText output.1.1 :: Meaning.Shared.rows output.1.2 ⟩

noncomputable def topics (told : Told) : List Topic :=
  told.outputs.zipIdx.map (outputTopic told.outputs.length) ++ last told

theorem topics_length (told : Told) : (topics told).length = told.outputs.length + 7 := by
  simp [topics, last]

theorem pages_are (w : Spec.Shared.Wallet) (told : Told) :
    Meaning.Shared.pages w told = warning w :: (topics told).flatMap Topic.pages := by
  simp only [Meaning.Shared.pages, topics, last, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, warning]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ rfl ?_))
  simp only [Told.warnings, heightPages, delayPages, List.append_assoc]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)))) <;> split <;> rfl

structure About (facts : core_rs.review.Facts) (told : Told) : Prop where
  count : facts.file.transaction.output_count.val = told.outputs.length
  shown : OutputView facts told
  others : facts.to_others.val = told.others
  ourselves : facts.to_ourselves.val = told.ourselves
  found : Found facts.payments.val facts.has_payment facts.has_own told.outputs
  fee : facts.fee.val = told.fee
  height : facts.lock_height.val = told.lockHeight
  delay : facts.delay.val = told.delay
  breakdown : told.others = (paymentsToOthers told.outputs).sum + lostToData told.outputs
  possible : told.others + told.ourselves ≤ maxMoney ∧ told.fee ≤ maxMoney
  few : told.outputs.length ≤ maxOutputs
variable {facts : core_rs.review.Facts} {told : Told}

/-- The payments that the fee is compared with, from what the review found. -/
theorem payments_are (h : About facts told) : told.payments =
    if facts.has_payment then facts.payments.val else facts.to_ourselves.val := by
  have none : paymentsToOthers told.outputs = [] ↔ ¬ told.HasPayment := by
    simp only [paymentsToOthers, List.filterMap_eq_nil_iff, Told.HasPayment, not_exists, not_and]
    refine forall₂_congr fun output _ => ?_
    rcases output with ⟨ _, _ | _ | _ | _ ⟩ <;> simp
  have paid := h.found.payment
  unfold Told.payments
  cases e : facts.has_payment
  · have := none.mpr fun yes => by simpa [e] using paid.mpr yes
    simp [this, h.ourselves]
  · have : paymentsToOthers told.outputs ≠ [] := fun empty => none.mp empty (paid.mp e)
    simp [this, h.breakdown, h.found.paid]

theorem topic_spec (h : About facts told) (i : Usize) (inside : i.val < told.outputs.length + 7) :
    payment_topic facts i ⦃ r => ∃ topic, r = .Ok topic ∧ Good topic ∧
      (topics told)[i.val]? = some (sharedMeaning topic) ⦄ := by
  have max : maxMoney = 2100000000000000 := rfl
  have possible := h.possible
  have count := h.count
  have e1 := h.others
  have e2 := h.ourselves
  have e3 := h.fee
  unfold payment_topic
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.output_count]
  split
  · rename_i lt
    have lt : i.val < told.outputs.length := by rw [← count]; scalar_tac
    step as ⟨ number, h1 ⟩
    step with h.shown i as ⟨ r, h2 ⟩
    rcases r with s | e
    swap
    · exact absurd h2 (by simp only; omega)
    question_mark
    refine ⟨ _, rfl, h2.2, ?_ ⟩
    rw [topics, List.getElem?_append_left (by simpa using lt), List.getElem?_map,
      List.getElem?_zipIdx, h2.1]
    simp [outputTopic, sharedMeaning, h1, count]
  rename_i ge
  have ge : told.outputs.length ≤ i.val := by rw [← count]; scalar_tac
  step as ⟨ k, h2 ⟩
  have h2 : k.val = i.val - told.outputs.length := by rw [← count]; scalar_tac
  have there : (topics told)[i.val]? = (last told)[k.val]? := by
    rw [topics, List.getElem?_append_right (by simpa using ge)]
    simp [h2]
  rw [there]
  have small : k.val < 7 := by omega
  unfold core_rs.pages.summary_topic
  rcases e : k.val with _ | _ | _ | _ | _ | _ | _ | n
  · simp only [WP.spec_ok]
    exact ⟨ _, rfl, trivial, by simp [sharedMeaning, last, meaning, e1, e2, e3] ⟩
  · simp only
    have paid := payments_are h
    split at paid <;> rename_i there <;> simp only [there, ite_true, Bool.false_eq_true, ite_false, Std.bind_ok]
    all_goals
      step as ⟨ twenty, h3 ⟩
      split <;> rename_i high <;> simp only [WP.spec_ok] <;> refine ⟨ _, rfl, trivial, ?_ ⟩
      · have : told.HighFee := by unfold Told.HighFee; scalar_tac
        simp [sharedMeaning, last, this, meaning, e3, paid]
      · have : ¬ told.HighFee := by unfold Told.HighFee; scalar_tac
        simp [sharedMeaning, last, this, meaning]
  · simp only
    have own : facts.has_own = true ↔ told.HasOwn := h.found.own
    split <;> rename_i yes <;> simp only [WP.spec_ok] <;> refine ⟨ _, rfl, trivial, ?_ ⟩
    · simp [sharedMeaning, last, own.mp yes]
    · simp [sharedMeaning, last, mt own.mpr yes, meaning]
  · simp only
    have paid : facts.has_payment = true ↔ told.HasPayment := h.found.payment
    split <;> rename_i yes <;> simp only [WP.spec_ok] <;> refine ⟨ _, rfl, trivial, ?_ ⟩
    · simp [sharedMeaning, last, paid.mp yes, meaning]
    · simp [sharedMeaning, last, mt paid.mpr yes]
  · simp only
    split
    · rename_i nonzero
      have ne : told.lockHeight ≠ 0 := fun eq =>
        bne_iff_ne.mp nonzero (UScalar.eq_of_val_eq (h.height.trans eq))
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [sharedMeaning, last, ne, meaning, h.height] ⟩
    · rename_i zero
      have eq : facts.lock_height = 0#u32 := not_not.mp (mt bne_iff_ne.mpr zero)
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [sharedMeaning, last, ← h.height, eq, meaning] ⟩
  · simp only
    split
    · rename_i nonzero
      have ne : told.delay ≠ 0 := fun eq =>
        bne_iff_ne.mp nonzero (UScalar.eq_of_val_eq (h.delay.trans eq))
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [sharedMeaning, last, ne, meaning, h.delay] ⟩
    · rename_i zero
      have eq : facts.delay = 0#u32 := not_not.mp (mt bne_iff_ne.mpr zero)
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [sharedMeaning, last, ← h.delay, eq, meaning] ⟩
  · simp only [WP.spec_ok]
    exact ⟨ _, rfl, trivial, by simp [sharedMeaning, last] ⟩
  · omega

/-- The pages of the topics from position `i` on. -/
noncomputable def from' (told : Told) (i : Nat) : List Page :=
  ((topics told).drop i).flatMap Topic.pages

theorem from_next {i : Nat} {topic : Topic} (h : (topics told)[i]? = some topic) :
    from' told i = topic.pages ++ from' told (i + 1) := by
  obtain ⟨ lt, rfl ⟩ := List.getElem?_eq_some_iff.mp h
  rw [from', List.drop_eq_getElem_cons lt, List.flatMap_cons]; rfl


theorem from_zero (told : Told) : from' told 0 = (topics told).flatMap Topic.pages := rfl

theorem page_loop_spec (h : About facts told) (iter : core.ops.range.Range Usize)
    (n : Usize) (last : iter.end.val = told.outputs.length + 7)
    :
    shared_page_loop iter facts.file.head facts.file.transaction.version
      facts.file.transaction.input_count facts.file.transaction.inputs
      facts.file.transaction.output_count facts.file.transaction.outputs
      facts.file.transaction.lock_time facts.file.transaction.maps facts.file.inputs facts.file.outputs facts.wallet.master
      facts.wallet.fingerprint facts.wallet.keys facts.limit facts.fee facts.to_others
      facts.to_ourselves facts.payments facts.has_payment facts.has_own facts.lock_height
      facts.delay n ⦃ r =>
        match r with
        | .Ok rust => ∃ page, (from' told iter.start.val)[n.val]? = some page ∧
            Meaning.Says rust page
        | .Err _ => (from' told iter.start.val).length ≤ n.val ⦄ := by
  unfold shared_page_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with topic_spec h iter.start (by omega) as ⟨ r, topic, e, good, there ⟩
    subst e
    question_mark
    rw [from_next there]
    step with topic_pages_spec topic good as ⟨count, h2⟩
    split
    · rename_i here
      have here : n.val < (sharedMeaning topic).pages.length := by rw [← h2]; scalar_tac
      step with show_topic_spec topic n good here as ⟨rust, page, at_k, same⟩
      exact ⟨page, by rw [List.getElem?_append_left here]; exact at_k, same⟩
    · rename_i later
      have later : (sharedMeaning topic).pages.length ≤ n.val := by rw [← h2]; scalar_tac
      step as ⟨k, h4⟩
      apply WP.spec_mono (page_loop_spec h iter' k (by rw [he, last]))
      rw [hs, show k.val = n.val - (sharedMeaning topic).pages.length by omega]
      rintro (rust | e) h5
      · rwa [List.getElem?_append_right later]
      · simp only [List.length_append] at h5 ⊢; omega
  · simp only [WP.spec_ok]
    rw [from', List.drop_eq_nil_of_le (by rw [topics_length]; omega)]; simp
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem page_spec (h : About facts told) (n : Usize) :
    shared_page facts n ⦃ r =>
      match r with
      | .Ok rust => ∃ page, (from' told 0)[n.val]? = some page ∧ Meaning.Says rust page
      | .Err _ => (from' told 0).length ≤ n.val ⦄ := by
  unfold shared_page
  have seven_topics : core_rs.pages.LAST_TOPICS.val = 7 := by simp [core_rs.pages.LAST_TOPICS]
  have count := h.count
  have few := h.few
  have limit : maxOutputs = 64 := rfl
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.output_count]
  step as ⟨ all, h1 ⟩
  have := page_loop_spec h { start := 0#usize, «end» := all } n
    (by simp only; omega)
  exact this




private theorem count_loop (h : About facts told) (iter : core.ops.range.Range Usize)
    (count n : Usize) (last : iter.end.val = told.outputs.length + 7)
    (made : shared_pages_loop iter facts.file.head facts.file.transaction.version
      facts.file.transaction.input_count facts.file.transaction.inputs
      facts.file.transaction.output_count facts.file.transaction.outputs
      facts.file.transaction.lock_time facts.file.transaction.maps facts.file.inputs facts.file.outputs facts.wallet.master
      facts.wallet.fingerprint facts.wallet.keys facts.limit facts.fee facts.to_others
      facts.to_ourselves facts.payments facts.has_payment facts.has_own facts.lock_height
      facts.delay count = ok (Ok n)) :
    n.val = count.val + (from' told iter.start.val).length := by
  unfold shared_pages_loop at made
  obtain ⟨⟨o, next⟩, stepEq, info⟩ := comes_back (next_usize_spec iter)
  rw [stepEq, Std.bind_ok] at made
  rcases info with ⟨lt, rfl, hs, he⟩ | ⟨ge, rfl⟩
  · obtain ⟨r, read, topic, rfl, good, there⟩ := comes_back (topic_spec h iter.start (by omega))
    obtain ⟨k, sized, size⟩ := comes_back (topic_pages_spec topic good)
    simp [read, branch_ok, sized] at made
    cases e : count + k using Result.cases with
    | div => simp [e] at made
    | vis a b => simp [e] at made
    | ret total =>
      rw [e, Std.bind_ok] at made
      have sum := UScalar.add_equiv count k
      rw [e] at sum
      have eq : total.val = count.val + k.val := sum.2.1
      rw [count_loop h next total n (by rw [he, last]) made, hs, eq, size, from_next there,
        List.length_append, Nat.add_assoc]
  · simp at made
    rw [from', List.drop_eq_nil_of_le (by rw [topics_length]; omega)]
    simp [made]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega


theorem session_count {review : core_rs.shared_review.SharedReview}
    (h : About review.facts told) {start : SharedPaymentSession}
    (made : SharedPaymentSession.new review = ok (Ok start)) :
    start.count.val = 1 + (from' told 0).length := by
  unfold SharedPaymentSession.new at made
  cases e : shared_pages review.facts using Result.cases with
  | div => simp [e] at made
  | vis a b => simp [e] at made
  | ret r =>
    rw [e, Std.bind_ok] at made
    rcases r with n | err
    swap
    · simp [branch_err, residual_err] at made
    simp only [branch_ok, Std.bind_ok] at made
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective made)
    unfold shared_pages at e
    simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
      core_rs.unsigned.UnsignedTransaction.impl.output_count] at e
    cases a : review.facts.file.transaction.output_count + core_rs.pages.LAST_TOPICS using Result.cases with
    | div => simp [a] at e
    | vis b c => simp [a] at e
    | ret total =>
      rw [a, Std.bind_ok] at e
      have sum := UScalar.add_equiv review.facts.file.transaction.output_count core_rs.pages.LAST_TOPICS
      rw [a] at sum
      have last : total.val = told.outputs.length + 7 := by
        rw [← h.count, ← show core_rs.pages.LAST_TOPICS.val = 7 by simp [core_rs.pages.LAST_TOPICS]]
        exact sum.2.1
      exact count_loop h ⟨0#usize, total⟩ 1#usize n last e


theorem payment_about {r : SharedReview} {wallet w signer file p t inputs ds}
    (reviewed : Reviewed r wallet w signer file p t inputs ds) :
    About r.facts (tells t (inputs.map (·.1)) ds) := by
  have payment := reviewed.payment
  have h := reviewed.slots.encoded
  have len : ds.length = t.outputs.length := by
    simpa [h.valid.outputMaps] using payment.goesTo.length_eq.symm
  have outputs : (tells t (inputs.map (·.1)) ds).outputs.length = t.outputs.length := by
    simp [tells, len]
  have parts := total_parts (outputs := t.outputs) (ds := ds) len
  have possible := payment.possible
  have covered := payment.covered
  obtain ⟨n, fee, amount⟩ := reviewed.shows.fee
  unfold SharedReview.fee at fee
  obtain rfl := Result.ok_injective fee
  exact {
    count := by rw [reviewed.same, outputs]; exact h.transaction.output_count
    shown := reviewed.view
    height := reviewed.shows.height
    delay := reviewed.shows.delay
    others := reviewed.shows.others
    ourselves := reviewed.shows.ourselves
    found := reviewed.found
    fee := amount
    breakdown := others_breakdown t.outputs ds
    possible := by
      simp only [tells]
      exact ⟨le_trans (show _ ≤ total t.outputs by omega) (le_trans covered possible),
        le_trans (Nat.sub_le _ _) possible⟩
    few := by rw [outputs]; exact h.transaction.unsigned.2.2 }

theorem payment_page {r : SharedReview} {wallet w signer file p t inputs ds}
    (reviewed : Reviewed r wallet w signer file p t inputs ds) (session : SharedPaymentSession)
    (same : session.review = r) :
    let pages := Meaning.Shared.pages w (tells t (inputs.map (·.1)) ds)
    SharedPaymentSession.page session ⦃ result => match result with
      | Ok rust => ∃ page, pages[session.position.val]? = some page ∧ Meaning.Says rust page
      | Err _ => pages.length ≤ session.position.val ⦄ := by
  dsimp only
  rw [pages_are]
  unfold SharedPaymentSession.page
  rw [same]
  split
  · rename_i zero
    step as ⟨blank, fresh⟩
    simp only [lift, Std.bind_ok]
    have short := decimal_length (UScalar.cast .U64 r.required)
    rw [U8.cast_U64_val_eq] at short
    step with push_number_spec blank _ [] fresh (by simp) as ⟨a, ha⟩
    refine then_words (ascii " of ") ha (by rfl) (by simp [ascii]; omega) fun b hb => ?_
    step with push_number_spec b _ _ hb (by simp [ascii]; omega) as ⟨threshold, ht⟩
    rw [U8.cast_U64_val_eq, usize_as_u64, reviewed.threshold, reviewed.count, List.nil_append] at ht
    refine WP.spec_bind (fixed_spec _ (ascii "Shared wallet") (by rfl) (by decide)) ?_
    intro t0 h0
    refine WP.spec_bind (fixed_spec _ (ascii "This device adds") (by rfl) (by decide)) ?_
    intro t1 h1
    refine WP.spec_bind (fixed_spec _ (ascii "one signature.") (by rfl) (by decide)) ?_
    intro t2 h2
    refine WP.spec_bind (fixed_spec _ (ascii "Other signatures") (by rfl) (by decide)) ?_
    intro t3 h3
    refine WP.spec_bind (fixed_spec _ (ascii "are not checked.") (by rfl) (by decide)) ?_
    intro t4 h4
    simp only [WP.spec_ok]
    refine ⟨warning w, by rw [zero]; rfl, holds_reads h0, ?_⟩
    exact .cons (holds_reads ht) (.cons (holds_reads h1) (.cons (holds_reads h2)
      (.cons (holds_reads h3) (.cons (holds_reads h4) (.cons (holds_reads fresh) .nil)))))
  · rename_i ne
    have pos : 0 < session.position.val := by scalar_tac
    step as ⟨n, hn⟩
    have eq : session.position.val = n.val + 1 := by scalar_tac
    apply WP.spec_mono (page_spec (payment_about reviewed) n)
    rw [eq, from_zero]
    rintro (_ | _) result
    · exact result
    · simp only [List.length_cons]; omega


theorem all_pages {r : SharedReview} {wallet w signer file p t inputs ds}
    (reviewed : Reviewed r wallet w signer file p t inputs ds)
    {start finish : SharedPaymentSession} {seen : List SharedPaymentSession}
    (init : SharedPaymentSession.new r = ok (Ok start))
    (last : finish.position.val + 1 = start.count.val)
    (history : ∀ i < start.count.val, ∃ s ∈ seen, s.review = r ∧ s.count = start.count ∧
      s.position.val = i) :
    Meaning.Shared.PaymentSeen w (tells t (inputs.map (·.1)) ds) finish seen := by
  have count : start.count.val = (Meaning.Shared.pages w (tells t (inputs.map (·.1)) ds)).length := by
    rw [session_count (payment_about reviewed) init, from_zero, pages_are,
      List.length_cons, Nat.add_comm]
  refine ⟨last.trans count, ?_⟩
  intro i page atPage
  have lt := (List.getElem?_eq_some_iff.mp atPage).choose
  obtain ⟨s, mem, same, _, pos⟩ := history i (by rw [count]; exact lt)
  obtain ⟨answer, showEq, result⟩ := comes_back (payment_page reviewed s same)
  rcases answer with shown | e
  · obtain ⟨actual, eq, matchesPage⟩ := result
    rw [pos, atPage] at eq
    obtain rfl := Option.some.inj eq
    exact ⟨s, mem, pos, shown, showEq, matchesPage⟩
  · simp only at result
    omega

end Proofs.Shared
