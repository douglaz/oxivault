import OxivaultSigner.Proofs.Rows

/-! # The pages of a review -/

open Aeneas Aeneas.Std Result
open core_rs.address (Text)

namespace Proofs.Pages

open Spec

/-! ## One page -/

theorem six (l : List (List UInt8)) (k : Nat) : (l.drop k).take 6 ++
      List.replicate (6 - ((l.drop k).take 6).length) [] =
    [l.getD k [], l.getD (k + 1) [], l.getD (k + 2) [], l.getD (k + 3) [], l.getD (k + 4) [],
      l.getD (k + 5) []] := by
  apply List.ext_getElem?
  intro i
  have at_k (j : Nat) : l.getD (k + j) [] = (l.drop k).getD j [] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show l.getD k [] = (l.drop k).getD 0 [] from at_k 0, at_k 1, at_k 2, at_k 3, at_k 4, at_k 5]
  generalize l.drop k = l
  rcases l with _ | ⟨ a, _ | ⟨ b, _ | ⟨ c, _ | ⟨ d, _ | ⟨ e, _ | ⟨ f, l ⟩ ⟩ ⟩ ⟩ ⟩ ⟩ <;> simp [List.replicate]

theorem holds_reads {t : Text} {s : List UInt8} (h : Holds t s) : Meaning.Reads t s :=
  comes_back (as_bytes_spec t s h)

theorem page_of_spec (topic : core_rs.pages.Topic) (n : Usize) (good : Good topic)
    (inside : n.val < (meaning topic).pages.length) :
    core_rs.pages.page_of topic n ⦃ r =>
      ∃ page, (meaning topic).pages[n.val]? = some page ∧ Meaning.Says r page ⦄ := by
  unfold core_rs.pages.page_of
  have e : core_rs.pages.ROWS.val = 6 := by simp [core_rs.pages.ROWS]
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  obtain ⟨ count, -, few, countable ⟩ := comes_back (row_count_spec topic good)
  simp only [Countable] at countable
  have inside : n.val < (cut 6 (meaning topic).rows).length := by
    simpa [Topic.pages, pagesOf] using inside
  have start := cut_inside (by decide) inside
  step as ⟨ first, h1 ⟩
  rw [e] at h1
  step with title_spec topic as ⟨ t, ht ⟩
  step with row_spec topic first good as ⟨ r1, w1 ⟩
  step as ⟨ i1, e1 ⟩
  step with row_spec topic i1 good as ⟨ r2, w2 ⟩
  step as ⟨ i2, e2 ⟩
  step with row_spec topic i2 good as ⟨ r3, w3 ⟩
  step as ⟨ i3, e3 ⟩
  step with row_spec topic i3 good as ⟨ r4, w4 ⟩
  step as ⟨ i4, e4 ⟩
  step with row_spec topic i4 good as ⟨ r5, w5 ⟩
  step as ⟨ i5, e5 ⟩
  step with row_spec topic i5 good as ⟨ r6, w6 ⟩
  refine ⟨ { title := (meaning topic).title, rows := (cut 6 (meaning topic).rows)[n.val] },
    by simp [Topic.pages, pagesOf, inside], holds_reads ht, ?_ ⟩
  have cut_is : (cut 6 (meaning topic).rows)[n.val] =
      ((meaning topic).rows.drop first.val).take 6 := by
    rw [← List.getD_eq_getElem _ [] inside, cut_get inside, h1, Nat.mul_comm]
  rw [e1] at w2; rw [e2] at w3; rw [e3] at w4; rw [e4] at w5; rw [e5] at w6
  simp only [cut_is, six, Array.make, Array.from_val]
  exact .cons (holds_reads w1) (.cons (holds_reads w2) (.cons (holds_reads w3)
    (.cons (holds_reads w4) (.cons (holds_reads w5) (.cons (holds_reads w6) .nil)))))

/-! ## All topics -/

def outputTopic (count : Nat) (output : (Nat × Destination) × Nat) : Topic :=
  ⟨ outputTitle (output.2 + 1) count output.1.2, amountText output.1.1 :: output.1.2.rows ⟩

open Classical in
/-- The topics behind the outputs. -/
noncomputable def last (told : Told) : List Topic :=
  [⟨ ascii "Totals", [ascii "To others", amountText told.others, ascii "To you besides change",
      amountText told.ourselves, ascii "Fee", amountText told.fee] ⟩,
    if told.HighFee then ⟨ ascii "Warning: high fee", [ascii "The fee is above 5 %",
      ascii "of what is paid.", ascii "Fee", amountText told.fee, ascii "Paid",
      amountText told.payments] ⟩ else nothing,
    if told.HasOwn then meaning .OwnAddress else nothing,
    if told.HasPayment then nothing else meaning .NoPayment,
    if told.lockHeight = 0 then nothing else ⟨ ascii "Block height", heightRows told.lockHeight ⟩,
    if told.delay = 0 then nothing else ⟨ ascii "Age of the coins", delayRows told.delay ⟩,
    meaning .Question]

noncomputable def topics (told : Told) : List Topic :=
  told.outputs.zipIdx.map (outputTopic told.outputs.length) ++ last told

theorem topics_length (told : Told) : (topics told).length = told.outputs.length + 7 := by
  simp [topics, last]

theorem nothing_pages : nothing.pages = [] := rfl

theorem pages_are (told : Told) : told.pages = (topics told).flatMap Topic.pages := by
  simp only [Told.pages, topics, last, List.flatMap_append, List.flatMap_map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl ?_)
  simp only [Told.warnings, heightPages, delayPages, List.append_assoc]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl)))) <;> split <;> rfl

/-- What a Rust review holds is what it tells. -/
structure About (facts : core_rs.review.Facts) (told : Told) : Prop where
  count : facts.file.transaction.output_count.val = told.outputs.length
  shown : ∀ i : Usize, core_rs.review.shown facts.file facts.wallet facts.limit i ⦃ r =>
    match r with
    | .Ok s => told.outputs[i.val]? = some (s.amount.val, Meaning.destination s.destination) ∧
        Readable s.destination
    | .Err _ => told.outputs.length ≤ i.val ⦄
  others : facts.to_others.val = told.others
  ourselves : facts.to_ourselves.val = told.ourselves
  fee : facts.fee.val = told.fee
  height : facts.lock_height.val = told.lockHeight
  delay : facts.delay.val = told.delay
  breakdown : told.others = (paymentsToOthers told.outputs).sum + lostToData told.outputs
  possible : told.others + told.ourselves ≤ maxMoney ∧ told.fee ≤ maxMoney
  few : told.outputs.length ≤ maxOutputs
  countable : told.pages.length ≤ Usize.max

/-- Whether an output is of the kind that a warning looks for. -/
def Is : core_rs.pages.Kind → Destination → Prop
  | .OwnAddress, d => ∃ p a, d = .own p a
  | .Payment, d => ∃ a, d = .address a

theorem is_spec (d : core_rs.review.Destination) (kind : core_rs.pages.Kind) :
    core_rs.pages.is d kind ⦃ r => r = true ↔ Is kind (Meaning.destination d) ⦄ := by
  unfold core_rs.pages.is
  rcases kind with _ | _ <;> rcases d with _ | _ | _ | _ <;> simp [Is, Meaning.destination]

variable {facts : core_rs.review.Facts} {told : Told}

theorem has_loop_spec (h : About facts told) (iter : core.ops.range.Range Usize)
    (kind : core_rs.pages.Kind) (last : iter.end.val = told.outputs.length) :
    core_rs.pages.has_loop iter facts.file.head facts.file.transaction.version
      facts.file.transaction.input_count facts.file.transaction.inputs
      facts.file.transaction.output_count facts.file.transaction.outputs
      facts.file.transaction.lock_time facts.file.inputs facts.file.outputs facts.wallet.master
      facts.wallet.fingerprint facts.wallet.keys facts.limit kind ⦃ r => ∃ b, r = .Ok b ∧
        (b = true ↔ ∃ output ∈ told.outputs.drop iter.start.val, Is kind output.2) ⦄ := by
  unfold core_rs.pages.has_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · have inside : iter.start.val < told.outputs.length := by omega
    rw [List.drop_eq_getElem_cons inside]
    simp only
    step with h.shown iter.start as ⟨ r, h1 ⟩
    rcases r with s | e
    swap
    · exact absurd h1 (by simp only; omega)
    question_mark
    obtain ⟨ h1, - ⟩ := h1
    rw [List.getElem?_eq_getElem inside] at h1
    have h1 := Option.some.inj h1
    step with is_spec s.destination kind as ⟨ b, h2 ⟩
    split
    · rename_i yes
      simp only [WP.spec_ok]
      exact ⟨ true, rfl, by simp only [true_iff]; exact ⟨ _, List.mem_cons_self, by
        rw [h1]; exact h2.mp yes ⟩ ⟩
    · rename_i no
      apply WP.spec_mono (has_loop_spec h iter' kind (by rw [he, last]))
      rintro _ ⟨ b, rfl, h3 ⟩
      refine ⟨ b, rfl, h3.trans ?_ ⟩
      rw [hs]
      constructor
      · rintro ⟨ o, mem, is ⟩
        exact ⟨ o, List.mem_cons_of_mem _ mem, is ⟩
      · rintro ⟨ o, mem, is ⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [h1] at is
          exact absurd (h2.mpr is) no
        · exact ⟨ o, mem, is ⟩
  · simp only [WP.spec_ok]
    exact ⟨ false, rfl, by rw [List.drop_eq_nil_of_le (by omega)]; simp ⟩
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem has_spec (h : About facts told) (kind : core_rs.pages.Kind) :
    core_rs.pages.has facts kind ⦃ r => ∃ b, r = .Ok b ∧
      (b = true ↔ ∃ output ∈ told.outputs, Is kind output.2) ⦄ := by
  unfold core_rs.pages.has
  simpa [core_rs.psbt.Psbt.impl.transaction,
    core_rs.unsigned.UnsignedTransaction.impl.output_count] using
    has_loop_spec h { start := 0#usize, «end» := facts.file.transaction.output_count } kind h.count

theorem payments_loop_spec (h : About facts told) (iter : core.ops.range.Range Usize)
    (paid : U64) (found : Bool) (last : iter.end.val = told.outputs.length)
    (small : paid.val + (paymentsToOthers (told.outputs.drop iter.start.val)).sum ≤ maxMoney) :
    core_rs.pages.payments_loop iter facts.file.head facts.file.transaction.version
      facts.file.transaction.input_count facts.file.transaction.inputs
      facts.file.transaction.output_count facts.file.transaction.outputs
      facts.file.transaction.lock_time facts.file.inputs facts.file.outputs facts.wallet.master
      facts.wallet.fingerprint facts.wallet.keys facts.limit facts.to_ourselves paid found ⦃ r =>
        let rest := paymentsToOthers (told.outputs.drop iter.start.val)
        ∃ n, r = .Ok n ∧ n.val =
          if !found && rest.isEmpty then told.ourselves else paid.val + rest.sum ⦄ := by
  unfold core_rs.pages.payments_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · have inside : iter.start.val < told.outputs.length := by omega
    step with h.shown iter.start as ⟨ r, h1 ⟩
    rcases r with s | e
    swap
    · exact absurd h1 (by simp only; omega)
    question_mark
    obtain ⟨ h1, - ⟩ := h1
    rw [List.getElem?_eq_getElem inside] at h1
    rw [List.drop_eq_getElem_cons inside, Option.some.inj h1, ← hs] at small ⊢
    have max : maxMoney = 2100000000000000 := rfl
    split <;> rename_i e <;>
      simp only [e, Meaning.destination, paymentsToOthers, List.filterMap_cons, List.sum_cons] at small ⊢
    all_goals try exact payments_loop_spec h iter' paid found (by rw [he, last]) small
    step as ⟨ next, eq ⟩
    apply WP.spec_mono (payments_loop_spec h iter' next true (by rw [he, last])
      (by unfold paymentsToOthers; omega))
    rintro _ ⟨ n, rfl, hn ⟩
    exact ⟨ n, rfl, by simp [paymentsToOthers] at hn ⊢; omega ⟩
  · rw [List.drop_eq_nil_of_le (by omega)]
    cases found <;> simp [paymentsToOthers, h.ourselves]
termination_by iter.end.val - iter.start.val
decreasing_by all_goals (rw [he, hs]; omega)

theorem payments_spec (h : About facts told) :
    core_rs.pages.payments facts ⦃ r => ∃ n, r = .Ok n ∧ n.val = told.payments ⦄ := by
  have small : (paymentsToOthers told.outputs).sum ≤ maxMoney := by
    have := h.breakdown
    have := h.possible
    omega
  unfold core_rs.pages.payments
  simpa [core_rs.psbt.Psbt.impl.transaction,
    core_rs.unsigned.UnsignedTransaction.impl.output_count, Told.payments, h.breakdown] using
    payments_loop_spec h { start := 0#usize, «end» := facts.file.transaction.output_count }
      0#u64 false h.count (by simpa using small)

theorem topic_spec (h : About facts told) (i : Usize) (inside : i.val < told.outputs.length + 7) :
    core_rs.pages.topic facts i ⦃ r => ∃ topic, r = .Ok topic ∧ Good topic ∧
      (topics told)[i.val]? = some (meaning topic) ⦄ := by
  have max : maxMoney = 2100000000000000 := rfl
  have possible := h.possible
  have count := h.count
  have e1 := h.others
  have e2 := h.ourselves
  have e3 := h.fee
  unfold core_rs.pages.topic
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
    simp [outputTopic, meaning, h1, count]
  rename_i ge
  have ge : told.outputs.length ≤ i.val := by rw [← count]; scalar_tac
  step as ⟨ k, h2 ⟩
  have h2 : k.val = i.val - told.outputs.length := by rw [← count]; scalar_tac
  have there : (topics told)[i.val]? = (last told)[k.val]? := by
    rw [topics, List.getElem?_append_right (by simpa using ge)]
    simp [h2]
  rw [there]
  have small : k.val < 7 := by omega
  rcases e : k.val with _ | _ | _ | _ | _ | _ | _ | n
  · simp only [WP.spec_ok]
    exact ⟨ _, rfl, trivial, by simp [last, meaning, e1, e2, e3] ⟩
  · simp only
    step with payments_spec h as ⟨ r, paid, eq, h1 ⟩
    subst eq
    question_mark
    step as ⟨ twenty, h3 ⟩
    have is_high : told.HighFee ↔ twenty > paid := by
      simp only [Told.HighFee, gt_iff_lt, UScalar.lt_equiv]
      rw [h3, h1, e3]
      have : (20#u64).val = 20 := rfl
      omega
    split
    · rename_i high
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by
        simp [last, is_high.mpr high, meaning, e3, h1] ⟩
    · rename_i low
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, mt is_high.mp low, meaning] ⟩
  · simp only
    step with has_spec h .OwnAddress as ⟨ r, b, e, h3 ⟩
    subst e
    question_mark
    split
    · rename_i yes
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, show told.HasOwn from h3.mp yes] ⟩
    · rename_i no
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, show ¬ told.HasOwn from mt h3.mpr no, meaning] ⟩
  · simp only
    step with has_spec h .Payment as ⟨ r, b, e, h3 ⟩
    subst e
    question_mark
    split
    · rename_i yes
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, show told.HasPayment from h3.mp yes, meaning] ⟩
    · rename_i no
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, show ¬ told.HasPayment from mt h3.mpr no] ⟩
  · simp only
    split
    · rename_i nonzero
      have ne : told.lockHeight ≠ 0 := fun eq =>
        bne_iff_ne.mp nonzero (UScalar.eq_of_val_eq (h.height.trans eq))
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, ne, meaning, h.height] ⟩
    · rename_i zero
      have eq : facts.lock_height = 0#u32 := not_not.mp (mt bne_iff_ne.mpr zero)
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, ← h.height, eq, meaning] ⟩
  · simp only
    split
    · rename_i nonzero
      have ne : told.delay ≠ 0 := fun eq =>
        bne_iff_ne.mp nonzero (UScalar.eq_of_val_eq (h.delay.trans eq))
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, ne, meaning, h.delay] ⟩
    · rename_i zero
      have eq : facts.delay = 0#u32 := not_not.mp (mt bne_iff_ne.mpr zero)
      simp only [WP.spec_ok]
      exact ⟨ _, rfl, trivial, by simp [last, ← h.delay, eq, meaning] ⟩
  · simp only [WP.spec_ok]
    exact ⟨ _, rfl, trivial, by simp [last] ⟩
  · omega

/-! ## Counting the pages, and finding one -/

/-- The pages of the topics from position `i` on. -/
noncomputable def from' (told : Told) (i : Nat) : List Page :=
  ((topics told).drop i).flatMap Topic.pages

theorem from_next {i : Nat} {topic : Topic} (h : (topics told)[i]? = some topic) :
    from' told i = topic.pages ++ from' told (i + 1) := by
  obtain ⟨ lt, rfl ⟩ := List.getElem?_eq_some_iff.mp h
  rw [from', List.drop_eq_getElem_cons lt, List.flatMap_cons]; rfl

theorem pages_of_rows (topic : Topic) : topic.pages.length = (topic.rows.length + 5) / 6 := by
  simp [Topic.pages, pagesOf, cut_length]

theorem page_count_loop_spec (h : About facts told) (iter : core.ops.range.Range Usize)
    (count : Usize) (last : iter.end.val = told.outputs.length + 7)
    (small : count.val + (from' told iter.start.val).length ≤ Usize.max) :
    core_rs.pages.page_count_loop iter facts.file.head facts.file.transaction.version
      facts.file.transaction.input_count facts.file.transaction.inputs
      facts.file.transaction.output_count facts.file.transaction.outputs
      facts.file.transaction.lock_time facts.file.inputs facts.file.outputs facts.wallet.master
      facts.wallet.fingerprint facts.wallet.keys facts.limit facts.fee facts.to_others
      facts.to_ourselves facts.lock_height facts.delay count ⦃ r => ∃ n, r = .Ok n ∧
        n.val = count.val + (from' told iter.start.val).length ⦄ := by
  unfold core_rs.pages.page_count_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with topic_spec h iter.start (by omega) as ⟨ r, topic, e, good, there ⟩
    subst e
    question_mark
    rw [from_next there, List.length_append] at small ⊢
    step with row_count_spec topic good as ⟨ rows, h1, _ ⟩
    have rows6 : core_rs.pages.ROWS.val = 6 := by simp [core_rs.pages.ROWS]
    step with piece_count_spec rows core_rs.pages.ROWS (by omega) as ⟨ some_pages, h2 ⟩
    have h2 : some_pages.val = (meaning topic).pages.length := by
      rw [h2, rows6, h1, pages_of_rows]; omega
    step as ⟨ count', h3 ⟩
    apply WP.spec_mono (page_count_loop_spec h iter' count' (by rw [he, last])
      (by rw [hs, h3, h2]; omega))
    rintro _ ⟨ n, rfl, h4 ⟩
    exact ⟨ n, rfl, by rw [h4, hs, h3, h2]; omega ⟩
  · simp only [WP.spec_ok]
    refine ⟨ count, rfl, ?_ ⟩
    rw [from', List.drop_eq_nil_of_le (by rw [topics_length]; omega)]; simp
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem from_zero (told : Told) : from' told 0 = told.pages := by rw [pages_are]; rfl

theorem page_count_spec (h : About facts told) :
    core_rs.pages.page_count facts ⦃ r => ∃ n, r = .Ok n ∧ n.val = told.pages.length ⦄ := by
  unfold core_rs.pages.page_count
  have seven_topics : core_rs.pages.LAST_TOPICS.val = 7 := by simp [core_rs.pages.LAST_TOPICS]
  have count := h.count
  have few := h.few
  have limit : maxOutputs = 64 := rfl
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.output_count]
  step as ⟨ all, h1 ⟩
  have := page_count_loop_spec h { start := 0#usize, «end» := all } 0#usize
    (by simp only; omega) (by simpa [from_zero] using h.countable)
  simpa [from_zero] using this

theorem page_loop_spec (h : About facts told) (iter : core.ops.range.Range Usize)
    (n before : Usize) (last : iter.end.val = told.outputs.length + 7)
    (le : before.val ≤ n.val) :
    core_rs.pages.page_loop iter facts.file.head facts.file.transaction.version
      facts.file.transaction.input_count facts.file.transaction.inputs
      facts.file.transaction.output_count facts.file.transaction.outputs
      facts.file.transaction.lock_time facts.file.inputs facts.file.outputs facts.wallet.master
      facts.wallet.fingerprint facts.wallet.keys facts.limit facts.fee facts.to_others
      facts.to_ourselves facts.lock_height facts.delay n before ⦃ r =>
        match r with
        | .Ok rust => ∃ page, (from' told iter.start.val)[n.val - before.val]? = some page ∧
            Meaning.Says rust page
        | .Err _ => (from' told iter.start.val).length ≤ n.val - before.val ⦄ := by
  unfold core_rs.pages.page_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step with topic_spec h iter.start (by omega) as ⟨ r, topic, e, good, there ⟩
    subst e
    question_mark
    rw [from_next there]
    step with row_count_spec topic good as ⟨ rows, h1, _ ⟩
    have rows6 : core_rs.pages.ROWS.val = 6 := by simp [core_rs.pages.ROWS]
    step with piece_count_spec rows core_rs.pages.ROWS (by omega) as ⟨ count, h2 ⟩
    have h2 : count.val = (meaning topic).pages.length := by
      rw [h2, rows6, h1, pages_of_rows]; omega
    step as ⟨ k, h3 ⟩
    have h3 : k.val = n.val - before.val := by scalar_tac
    rw [← h3]
    split
    · rename_i here
      have here : k.val < (meaning topic).pages.length := by rw [← h2]; scalar_tac
      step with page_of_spec topic k good here as ⟨ rust, page, at_k, same ⟩
      exact ⟨ page, by rw [List.getElem?_append_left here]; exact at_k, same ⟩
    · rename_i later
      have later : (meaning topic).pages.length ≤ k.val := by rw [← h2]; scalar_tac
      step as ⟨ before', h4 ⟩
      apply WP.spec_mono (page_loop_spec h iter' n before' (by rw [he, last]) (by omega))
      rw [hs, show n.val - before'.val = k.val - (meaning topic).pages.length by omega]
      rintro (rust | e) h5
      · rwa [List.getElem?_append_right later]
      · simp only [List.length_append] at h5 ⊢; omega
  · simp only [WP.spec_ok]
    rw [from', List.drop_eq_nil_of_le (by rw [topics_length]; omega)]; simp
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem page_spec (h : About facts told) (n : Usize) :
    core_rs.pages.page facts n ⦃ r =>
      match r with
      | .Ok rust => ∃ page, told.pages[n.val]? = some page ∧ Meaning.Says rust page
      | .Err _ => told.pages.length ≤ n.val ⦄ := by
  unfold core_rs.pages.page
  have seven_topics : core_rs.pages.LAST_TOPICS.val = 7 := by simp [core_rs.pages.LAST_TOPICS]
  have count := h.count
  have few := h.few
  have limit : maxOutputs = 64 := rfl
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.output_count]
  step as ⟨ all, h1 ⟩
  have := page_loop_spec h { start := 0#usize, «end» := all } n 0#usize
    (by simp only; omega) (by simp)
  simpa [from_zero] using this

end Proofs.Pages
