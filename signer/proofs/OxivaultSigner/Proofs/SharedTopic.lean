import OxivaultSigner.Proofs.SharedReview
import OxivaultSigner.Proofs.Pages

/-! # BIP-48 paths on output pages -/

open Aeneas Aeneas.Std Result core_rs.shared_review
open core_rs.address (Text)

namespace Proofs.Shared
open Spec Pages

def sharedMeaning : core_rs.pages.Topic → Topic
  | .Output number count s =>
    ⟨outputTitle number.val count.val (Meaning.destination s.destination),
      amountText s.amount.val :: Meaning.Shared.rows (Meaning.destination s.destination)⟩
  | t => meaning t

def PathRows (topic : core_rs.pages.Topic) (start : Usize) (path : Text) : Prop :=
  ∃ bytes before old, Holds path bytes ∧ start.val = before.length ∧ start.val ≤ 7 ∧
    (meaning topic).rows = before ++ old ∧ (sharedMeaning topic).rows = before ++ cut 20 bytes

theorem path_at_spec (topic : core_rs.pages.Topic) (good : Good topic) :
    path_at topic ⦃ answer => match answer with
      | none => sharedMeaning topic = meaning topic
      | some (start, path) => PathRows topic start path ⦄ := by
  unfold path_at
  cases topic with
  | Output n total s =>
    rcases s with ⟨amount, path | ⟨path, whom⟩ | address | data⟩
    · simp only [lift, Std.bind_ok]
      have short := decimal_length (UScalar.cast .U64 path.account)
      rw [U32.cast_U64_val_eq] at short
      refine WP.spec_bind (fixed_spec _ (ascii "m/48h/1h/") (by rfl) (by decide)) ?_
      intro a ha
      step with push_number_spec a _ _ ha (by decide) as ⟨b, hb⟩
      split <;> rename_i branch
      · refine then_words (ascii "h/2h/1/") hb (by rfl) (by simp [ascii]; omega) fun d hd => ?_
        step with push_number_spec d _ _ hd (by simp [ascii]; omega) as ⟨e, he⟩
        rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at he
        refine ⟨_, [amountText amount.val, ascii "comes back to you at"],
          pathRows (Meaning.path path), he, ?_, ?_, ?_, ?_⟩ <;>
          simp [meaning, sharedMeaning, Meaning.destination, Destination.rows, Meaning.Shared.rows,
            Meaning.Shared.sharedPath, Meaning.path, branch, Spec.Shared.ascii, ascii]
      · refine then_words (ascii "h/2h/0/") hb (by rfl) (by simp [ascii]; omega) fun d hd => ?_
        step with push_number_spec d _ _ hd (by simp [ascii]; omega) as ⟨e, he⟩
        rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at he
        refine ⟨_, [amountText amount.val, ascii "comes back to you at"],
          pathRows (Meaning.path path), he, ?_, ?_, ?_, ?_⟩ <;>
          simp [meaning, sharedMeaning, Meaning.destination, Destination.rows, Meaning.Shared.rows,
            Meaning.Shared.sharedPath, Meaning.path, branch, Spec.Shared.ascii, ascii]
    · obtain ⟨addr, holds⟩ := good
      have few := few_rows holds
      step with address_rows_spec whom addr holds as ⟨i, count⟩
      have len : (addressRows addr).length = i.val := by simp [addressRows, count]
      step as ⟨start, hs⟩
      have short := decimal_length (UScalar.cast .U64 path.account)
      rw [U32.cast_U64_val_eq] at short
      simp only [lift, Std.bind_ok]
      refine WP.spec_bind (fixed_spec _ (ascii "m/48h/1h/") (by rfl) (by decide)) ?_
      intro a ha
      step with push_number_spec a _ _ ha (by decide) as ⟨b, hb⟩
      split <;> rename_i branch
      · refine then_words (ascii "h/2h/1/") hb (by rfl) (by simp [ascii]; omega) fun d hd => ?_
        step with push_number_spec d _ _ hd (by simp [ascii]; omega) as ⟨e, he⟩
        rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at he
        refine ⟨_, amountText amount.val :: addressRows addr,
          pathRows (Meaning.path path), he, ?_, ?_, ?_, ?_⟩ <;>
          simp [meaning, sharedMeaning, Meaning.destination, Destination.rows, Meaning.Shared.rows,
            Meaning.Shared.sharedPath, Meaning.path, branch, holds_text holds, hs, len, ascii] <;> first | rfl | omega
      · refine then_words (ascii "h/2h/0/") hb (by rfl) (by simp [ascii]; omega) fun d hd => ?_
        step with push_number_spec d _ _ hd (by simp [ascii]; omega) as ⟨e, he⟩
        rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq] at he
        refine ⟨_, amountText amount.val :: addressRows addr,
          pathRows (Meaning.path path), he, ?_, ?_, ?_, ?_⟩ <;>
          simp [meaning, sharedMeaning, Meaning.destination, Destination.rows, Meaning.Shared.rows,
            Meaning.Shared.sharedPath, Meaning.path, branch, holds_text holds, hs, len, ascii] <;> first | rfl | omega
    · simp [sharedMeaning, meaning, Meaning.destination, Meaning.Shared.rows]
    · simp [sharedMeaning, meaning, Meaning.destination, Meaning.Shared.rows]
  | _ => simp [sharedMeaning]



theorem topic_pages_spec (topic : core_rs.pages.Topic) (good : Good topic) :
    topic_pages topic ⦃ r => r.val = (sharedMeaning topic).pages.length ⦄ := by
  have rows6 : core_rs.pages.ROWS.val = 6 := by simp [core_rs.pages.ROWS]
  have width : PATH_ROW.val = 20 := by simp [PATH_ROW]
  unfold topic_pages
  step with path_at_spec topic good as ⟨o, spec⟩
  rcases o with _ | ⟨start, path⟩
  · simp only
    step with row_count_spec topic good as ⟨n, count, _⟩
    step with piece_count_spec n core_rs.pages.ROWS (by omega) as ⟨k, hk⟩
    rw [spec, hk, rows6, count, pages_of_rows]; omega
  obtain ⟨bytes, before, old, holds, length, few, _, rows⟩ := spec
  have short := holds_length holds
  simp only
  refine WP.spec_bind (Pₘ := fun r : Usize => r.val = (sharedMeaning topic).rows.length) ?_ ?_
  step with as_bytes_spec path bytes holds as ⟨b, hb⟩
  step with piece_count_spec b.len PATH_ROW (by omega) as ⟨n, hn⟩
  have count : n.val = (cut 20 bytes).length := by
    rw [hn, width, cut_length, ← hb, bytes_length]; simp
  have bound : n.val ≤ 5 := by rw [count, cut_length]; omega
  step as ⟨total, ht⟩
  · rw [ht, count, rows, List.length_append, length]
  intro total ht
  step with piece_count_spec total core_rs.pages.ROWS (by omega) as ⟨k, hk⟩
  rw [hk, rows6, ht, pages_of_rows]; omega








private def Filled (lines : List (List UInt8)) (n i : Nat) (rows : Array Text 6#usize) : Prop :=
  ∀ j (lt : j < 6), Holds (rows.val[j]'(by simpa using lt))
    (if j < i then lines.getD (n * 6 + j) [] else [])

private theorem put_row {lines n} {i : Usize} {rows : Array Text 6#usize}
    (done : Filled lines n i.val rows) (_lt : i.val < 6)
    (text : Text) (h : Holds text (lines.getD (n * 6 + i.val) [])) :
    Filled lines n (i.val + 1) (rows.set i text) := by
  intro j hj
  have old := done j hj
  by_cases e : i.val = j
  · subst j; simpa [Array.set, List.getElem_set] using h
  · have eq : j < i.val + 1 ↔ j < i.val := by omega
    simpa [Array.set, List.getElem_set, e, eq] using old

private theorem fill_loop (topic : core_rs.pages.Topic) (n start : Usize) (path : Text)
    (stop : Usize) (rows : Array Text 6#usize) (i : Usize) (good : Good topic)
    (spec : PathRows topic start path) (last : stop.val = (sharedMeaning topic).rows.length)
    (small : n.val * 6 < stop.val) (le : i.val ≤ 6)
    (done : Filled (sharedMeaning topic).rows n.val i.val rows) :
    show_topic_loop topic n start path stop rows i
      ⦃ result => Filled (sharedMeaning topic).rows n.val 6 result ⦄ := by
  have width : PATH_ROW.val = 20 := by simp [PATH_ROW]
  have six : core_rs.pages.ROWS.val = 6 := by simp [core_rs.pages.ROWS]
  have info := spec
  obtain ⟨bytes, before, old, holds, length, few, singleRows, sharedRows⟩ := info
  have short := holds_length holds
  have finish : stop.val = start.val + (cut 20 bytes).length := by
    rw [last, sharedRows, List.length_append, length]
  have bound : stop.val ≤ 12 := by rw [finish, cut_length]; omega
  unfold show_topic_loop
  split
  swap
  · have eq : i.val = 6 := by scalar_tac
    rw [eq] at done; simpa using done
  have lt : i.val < 6 := by scalar_tac
  step as ⟨first, h1⟩
  step as ⟨j, h2⟩
  have pos : j.val = n.val * 6 + i.val := by rw [h2, h1, six]
  refine WP.spec_bind (Pₘ := Filled (sharedMeaning topic).rows n.val (i.val+1)) ?_ ?_
  · split
    · rename_i pre
      step with row_spec topic j good as ⟨text, ht⟩
      step as ⟨after, set⟩
      rw [set]
      apply put_row done lt
      have inside : j.val < before.length := by scalar_tac
      rw [← pos, sharedRows, List.getD_eq_getElem?_getD, List.getElem?_append_left inside]
      rwa [singleRows, List.getD_eq_getElem?_getD, List.getElem?_append_left inside] at ht
    · split
      · step with as_bytes_spec path bytes holds as ⟨b, hb⟩
        step as ⟨idx, hi⟩
        have inside : idx.val < (cut PATH_ROW.val bytes).length := by rw [width]; scalar_tac
        step with piece_spec b PATH_ROW idx bytes hb (by omega) (by omega) inside as ⟨text, ht⟩
        step as ⟨after, set⟩
        rw [set]
        apply put_row done lt
        rw [← pos, sharedRows, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by scalar_tac), ← length, ← hi]
        rwa [width, List.getD_eq_getElem?_getD] at ht
      · simp only [WP.spec_ok]
        intro k hk
        have prev := done k hk
        by_cases eq : i.val = k
        · subst k
          rw [ite_eq_left (by omega), ← pos, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by scalar_tac)]
          simpa using prev
        · simpa [show k < i.val + 1 ↔ k < i.val by omega] using prev
  · intro next updated
    step as ⟨j, hj⟩
    exact fill_loop topic n start path stop next j good spec last small (by omega)
      (by rw [hj]; exact updated)
termination_by 6 - i.val
decreasing_by scalar_tac



theorem show_topic_spec (topic : core_rs.pages.Topic) (n : Usize) (good : Good topic)
    (inside : n.val < (sharedMeaning topic).pages.length) :
    show_topic topic n ⦃ r =>
      ∃ page, (sharedMeaning topic).pages[n.val]? = some page ∧ Meaning.Says r page ⦄ := by
  unfold show_topic
  step with path_at_spec topic good as ⟨o, spec⟩
  rcases o with _ | ⟨start, path⟩
  · rw [spec] at inside ⊢
    exact page_of_spec topic n good inside
  have info := spec
  obtain ⟨bytes, before, old, holds, length, few, _, rows⟩ := info
  have short := holds_length holds
  have width : PATH_ROW.val = 20 := by simp [PATH_ROW]
  simp only
  step with as_bytes_spec path bytes holds as ⟨b, hb⟩
  step with piece_count_spec b.len PATH_ROW (by omega) as ⟨count, hc⟩
  have size : count.val = (cut 20 bytes).length := by
    rw [hc, width, cut_length, ← hb, bytes_length]; simp
  have bound : count.val ≤ 5 := by rw [size, cut_length]; omega
  step as ⟨stop, hs⟩
  have last : stop.val = (sharedMeaning topic).rows.length := by
    rw [hs, size, rows, List.length_append, length]
  have lt : n.val < (cut 6 (sharedMeaning topic).rows).length := by
    simpa [Topic.pages, pagesOf] using inside
  have small : n.val * 6 < stop.val := by
    rw [last, Nat.mul_comm]; exact cut_inside (by decide) lt
  step as ⟨blank, fresh⟩
  step with fill_loop topic n start path stop (Array.repeat 6#usize blank) 0#usize good spec last small (by simp)
    (by intro j hj; interval_cases j <;> simpa [Array.repeat_val] using fresh) as ⟨filled, done⟩
  step with title_spec topic as ⟨title, ht⟩
  have same : (meaning topic).title = (sharedMeaning topic).title := by cases topic <;> rfl
  rw [same] at ht
  refine ⟨⟨(sharedMeaning topic).title, (cut 6 (sharedMeaning topic).rows)[n.val]⟩,
    by simp [Topic.pages, pagesOf, lt], holds_reads ht, ?_⟩
  have eq : (cut 6 (sharedMeaning topic).rows)[n.val] =
      ((sharedMeaning topic).rows.drop (n.val * 6)).take 6 := by
    rw [← List.getD_eq_getElem _ [] lt, cut_get lt, Nat.mul_comm]
  simp only [eq, six]
  apply List.forall₂_iff_get.mpr
  refine ⟨by simp, ?_⟩
  intro i hi _
  have small : i < 6 := by simpa using hi
  have r := done i small
  rw [ite_eq_left small] at r
  have rd := holds_reads r
  interval_cases i <;> exact rd

end Proofs.Shared
