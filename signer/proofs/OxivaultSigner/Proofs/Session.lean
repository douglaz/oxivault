import OxivaultSigner.Proofs.Claims
import OxivaultSigner.Proofs.Pages

/-! # Sessions -/

open Aeneas Aeneas.Std Result
open core_rs.session (Session)

namespace Proofs.Pages

open Spec

/-! ## The pages can be counted

Each output has fewer pages than bytes in the file. -/

theorem compactSize_pos (n : Nat) : 1 ≤ (compactSize n).length := by
  unfold compactSize
  split_ifs <;> simp [littleEndian]

/-- What an output needs in the file is more than what it needs on the screen. -/
def Small (o : Spec.Output) (d : Destination) : Prop := d.rows.length ≤ 10 + o.script.length / 8

theorem few_output_pages (count : Nat) (os : List Spec.Output) (ds : List Destination)
    (small : List.Forall₂ Small os ds) (n : Nat) :
    2 * ((((os.map Output.amount).zip ds).zipIdx n).flatMap
      fun o => (outputTopic count o).pages).length ≤ (os.flatMap Output.bytes).length := by
  induction small generalizing n with
  | nil => simp
  | cons h _ ih =>
    rename_i o d os ds _
    have := ih (n + 1)
    have := compactSize_pos o.script.length
    simp only [List.map_cons, List.zip_cons_cons, List.zipIdx_cons, List.flatMap_cons,
      List.length_append, pages_of_rows, outputTopic, List.length_cons, Output.bytes, scriptBytes,
      littleEndian_length] at *
    simp only [Small] at h
    omega

theorem last_pages (told : Told) : ((last told).flatMap Topic.pages).length ≤ 7 := by
  simp only [last, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil,
    pages_of_rows]
  split_ifs <;> simp [nothing, meaning, heightRows, delayRows]

/-! ## What a review holds -/

variable {review : core_rs.review.Review} {bytes : List UInt8} {p : Psbt} {t : Spec.Transaction}
  {spent : List (Spec.Output × Key)} {ds : List Destination}

theorem told_length (r : Reviewable bytes (Meaning.wallet review.wallet) p t spent ds) :
    ds.length = t.outputs.length := by
  have := r.goesTo.length_eq
  rw [List.length_zip, r.encoded.1.outputMaps, Nat.min_self] at this
  exact this.symm

theorem shown_told (h : IsReview review p t spent ds)
    (r : Reviewable bytes (Meaning.wallet review.wallet) p t spent ds) (i : Usize) :
    core_rs.review.shown review.file review.wallet review.limit i ⦃ answer =>
      match answer with
      | .Ok s => (tells t (spent.map (·.1)) ds).outputs[i.val]? =
            some (s.amount.val, Meaning.destination s.destination) ∧ Readable s.destination ∧
          ∃ o, t.outputs[i.val]? = some o ∧ Small o (Meaning.destination s.destination)
      | .Err _ => (tells t (spent.map (·.1)) ds).outputs.length ≤ i.val ⦄ := by
  apply WP.spec_mono (shown_of_reviewable h.file r h.limit i)
  rintro (s | e) h1
  · obtain ⟨ m, o, hm, ho, goes, amount, readable ⟩ := h1
    obtain ⟨ d, at_i, goes' ⟩ := row_at r.goesTo hm ho
    obtain rfl := goesTo_unique goes goes'
    refine ⟨ ?_, readable, o, ho, ?_ ⟩
    · simp [tells, List.getElem?_zip_eq_some, ho, at_i, amount]
    · rcases e : s.destination with path | ⟨ path, whom ⟩ | whom | data <;> rw [e] at goes readable
      · have := few_path_rows path
        simp only [Small, Meaning.destination, Destination.rows, List.length_cons]; omega
      · obtain ⟨ text, holds ⟩ := readable
        have := few_path_rows path
        have := few_rows holds
        simp only [Small, Meaning.destination, Destination.rows, List.length_append,
          holds_text holds]
        omega
      · obtain ⟨ text, holds ⟩ := readable
        have := few_rows holds
        simp only [Small, Meaning.destination, Destination.rows, holds_text holds]; omega
      · obtain ⟨ -, script ⟩ := goes
        simp only [Small, Meaning.destination, Destination.rows, List.length_cons, dataRows,
          List.length_map, cut_length, script]
        omega
  · simp only [tells, List.length_zip, List.length_map, told_length r, Nat.min_self]
    exact h1

/-- The total leaving the wallet is exactly the sum of outside address payments and data. -/
theorem others_breakdown (os : List Spec.Output) (ds : List Destination) :
    totalTo Destination.isOther os ds =
      (paymentsToOthers ((os.map Output.amount).zip ds)).sum +
      lostToData ((os.map Output.amount).zip ds) := by
  induction os generalizing ds with
  | nil => simp [paymentsToOthers, lostToData, totalTo, total]
  | cons o os ih =>
    cases ds with
    | nil => simp [paymentsToOthers, lostToData, totalTo, total]
    | cons d ds =>
      have h := ih ds
      rw [totalTo_cons, h]
      cases d <;> simp [paymentsToOthers, lostToData, Destination.isOther] <;> omega

/-- The facts of a review tell what the specification says about the file. -/
theorem about (h : IsReview review p t spent ds)
    (r : Reviewable bytes (Meaning.wallet review.wallet) p t spent ds) :
    About { file := review.file, wallet := review.wallet, limit := review.limit, fee := review.fee,
            to_others := review.to_others, to_ourselves := review.to_ourselves,
            payments := review.payments, has_payment := review.has_payment, has_own := review.has_own,
            lock_height := review.lock_height, delay := review.delay }
      (tells t (spent.map (·.1)) ds) := by
  have len := told_length r
  have outputs : (tells t (spent.map (·.1)) ds).outputs.length = t.outputs.length := by
    simp [tells, len]
  have few : t.outputs.length ≤ maxOutputs := h.file.transaction.unsigned.2.2
  have parts := total_parts (outputs := t.outputs) (ds := ds) len
  have fee := h.fee
  have possible := r.possible
  refine {
    count := by rw [outputs]; exact h.file.transaction.output_count
    shown := fun i => WP.spec_mono (shown_told h r i) ?_
    height := h.height
    delay := h.delay
    others := h.others
    ourselves := h.ourselves
    found := h.found
    fee := by simp only [tells]; omega
    breakdown := others_breakdown t.outputs ds
    possible := by simp only [tells]; omega
    few := by rw [outputs]; exact few
    countable := ?_ }
  · rintro (s | e) h1
    · exact ⟨ h1.1, h1.2.1 ⟩
    · exact h1
  · have small : List.Forall₂ Small t.outputs ds := by
      refine List.forall₂_iff_get.mpr ⟨ len.symm, fun i h1 h2 => ?_ ⟩
      have big : t.outputs.length < Usize.max := by
        have : maxOutputs = 64 := rfl
        scalar_tac
      obtain ⟨ s, -, h3 ⟩ := comes_back (shown_told h r (UScalar.ofNatCore i (by scalar_tac)))
      rcases s with s | e
      · obtain ⟨ h3, -, o, h4, h5 ⟩ := h3
        simp only [UScalar.ofNatCore_val_eq] at h3 h4
        simp only [tells, List.getElem?_zip_eq_some] at h3
        rw [List.getElem?_eq_getElem h1] at h4
        rw [List.getElem?_eq_getElem h2] at h3
        simp only [List.get_eq_getElem]
        rw [Option.some.inj h4, Option.some.inj h3.2]
        exact h5
      · rw [outputs] at h3
        simp only [UScalar.ofNatCore_val_eq] at h3
        omega
    have most := few_output_pages (tells t (spent.map (·.1)) ds).outputs.length t.outputs ds small 0
    have region : (t.outputs.flatMap Output.bytes).length ≤ Usize.max := by
      rw [← h.file.transaction.outputs, bytes_length]
      exact review.file.transaction.outputs.property
    have lastBound := last_pages (tells t (spent.map (·.1)) ds)
    have max : 4294967295 ≤ Usize.max := by scalar_tac
    rw [pages_are, topics, List.flatMap_append, List.length_append, List.flatMap_map]
    have same : (tells t (spent.map (·.1)) ds).outputs = (t.outputs.map Output.amount).zip ds := rfl
    simp only [same] at most ⊢
    omega

/-! ## A session -/

/-- The session has this review, whose pages are those of `told`, and one of them is up. -/
structure Follows (s : Session) (review : core_rs.review.Review) (told : Told) : Prop where
  review : s.review = review
  count : s.count.val = told.pages.length
  position : s.position.val < told.pages.length

theorem some_page (told : Told) : 0 < told.pages.length := by
  have : question.length = 1 := rfl
  simp only [Told.pages, List.length_append]; omega

theorem review_page_count_spec (h : IsReview review p t spent ds)
    (r : Reviewable bytes (Meaning.wallet review.wallet) p t spent ds) :
    core_rs.pages.Review.page_count review ⦃ answer => ∃ n, answer = .Ok n ∧
      n.val = (tells t (spent.map (·.1)) ds).pages.length ⦄ := by
  unfold core_rs.pages.Review.page_count core_rs.review.Review.facts
  simp only [Std.bind_ok]
  exact page_count_spec (about h r)

theorem new_session_spec (h : IsReview review p t spent ds)
    (r : Reviewable bytes (Meaning.wallet review.wallet) p t spent ds) :
    Session.new review ⦃ answer => ∃ s, answer = .Ok s ∧ s.position.val = 0 ∧
      Follows s review (tells t (spent.map (·.1)) ds) ⦄ := by
  unfold Session.new
  step with review_page_count_spec h r as ⟨ answer, n, e, h1 ⟩
  subst e
  question_mark
  exact ⟨ _, rfl, rfl, rfl, h1, some_page _ ⟩

theorem session_page_spec {s : Session} (h : IsReview review p t spent ds)
    (r : Reviewable bytes (Meaning.wallet review.wallet) p t spent ds)
    (f : Follows s review (tells t (spent.map (·.1)) ds)) :
    Session.page s ⦃ answer => ∃ rust page, answer = .Ok rust ∧
      (tells t (spent.map (·.1)) ds).pages[s.position.val]? = some page ∧ Meaning.Says rust page ⦄ := by
  unfold Session.page core_rs.pages.Review.page core_rs.review.Review.facts
  simp only [Std.bind_ok, f.review]
  apply WP.spec_mono (page_spec (about h r) s.position)
  rintro (rust | e) h1
  · obtain ⟨ page, h1, h2 ⟩ := h1
    exact ⟨ rust, page, rfl, h1, h2 ⟩
  · exact absurd f.position (Nat.not_lt.mpr h1)

/-- What a key does to a session. -/
theorem press_spec {s : Session} {told : Told} (f : Follows s review told) (key : core_rs.session.Key) :
    Session.press s key ⦃ answer =>
      match answer with
      | .Reading s' => Follows s' review told ∧ s'.position.val ≤ s.position.val + 1
      | .Approved request => key = .Approve ∧ s.position.val + 1 = told.pages.length ∧
          core_rs.review.Review.decide review .Approve = ok (.Ok request)
      | .Cancelled => key = .Cancel ⦄ := by
  obtain ⟨ review', position, count ⟩ := s
  obtain ⟨ rfl, h1, h2 ⟩ := f
  simp only at h1 h2
  have h3 := count.hBounds
  unfold Session.press
  rcases key with _ | _ | _ | _
  · simp only
    step as ⟨ i, h4 ⟩
    split
    · rename_i lt
      have lt : i.val < count.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨ ⟨ rfl, h1, by simp only; omega ⟩, by omega ⟩
    · simp only [WP.spec_ok]
      exact ⟨ ⟨ rfl, h1, h2 ⟩, Nat.le_succ _ ⟩
  · simp only
    split
    · step as ⟨ i, h4 ⟩
      exact ⟨ ⟨ rfl, h1, by simp only; scalar_tac ⟩, by scalar_tac ⟩
    · simp only [WP.spec_ok]
      exact ⟨ ⟨ rfl, h1, h2 ⟩, Nat.le_succ _ ⟩
  · simp only
    step as ⟨ i, h4 ⟩
    split
    · rename_i e
      have e : i.val = count.val := by rw [e]
      simp only [core_rs.review.Review.decide, Std.bind_ok, WP.spec_ok]
      exact ⟨ by omega, trivial ⟩
    · simp only [WP.spec_ok]
      exact ⟨ ⟨ rfl, h1, h2 ⟩, Nat.le_succ _ ⟩
  · simp only [WP.spec_ok]

/-- The next key goes to the next page. -/
theorem next_spec {s : Session} {told : Told} (f : Follows s review told)
    (more : s.position.val + 1 < told.pages.length) :
    Session.press s .Next ⦃ answer => ∃ s', answer = .Reading s' ∧ s'.position.val = s.position.val + 1 ⦄ := by
  obtain ⟨ review', position, count ⟩ := s
  obtain ⟨ rfl, h1, h2 ⟩ := f
  simp only at h1 h2 more
  have h3 := count.hBounds
  unfold Session.press
  simp only
  step as ⟨ i, h4 ⟩
  rw [if_pos (by scalar_tac)]
  simp only [WP.spec_ok]
  exact ⟨ _, rfl, h4 ⟩

/-- On the last page the user can approve. -/
theorem approve_spec {s : Session} {told : Told} (f : Follows s review told)
    (last : s.position.val + 1 = told.pages.length) :
    Session.press s .Approve ⦃ answer => ∃ request, answer = .Approved request ⦄ := by
  obtain ⟨ review', position, count ⟩ := s
  obtain ⟨ rfl, h1, h2 ⟩ := f
  simp only at h1 h2 last
  have h3 := count.hBounds
  unfold Session.press
  simp only
  step as ⟨ i, h4 ⟩
  rw [if_pos (UScalar.eq_of_val_eq (by omega))]
  simp only [core_rs.review.Review.decide, Std.bind_ok, WP.spec_ok]
  exact ⟨ _, rfl ⟩

end Proofs.Pages
