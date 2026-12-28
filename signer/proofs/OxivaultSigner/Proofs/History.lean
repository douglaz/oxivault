import OxivaultSigner.Proofs.Session
import OxivaultSigner.Proofs.Width

/-! # What the user has seen in a session -/

open Aeneas Aeneas.Std Result
open core_rs.session (Session)

namespace Proofs.Pages

open Spec

variable {review : core_rs.review.Review} {bytes : List UInt8} {p : Psbt} {t : Spec.Transaction}
  {spent : List (Spec.Output × Key)} {ds : List Destination}

/-- Every page up to the current one was current in one of the sessions `seen`. -/
structure History (s : Session) (seen : List Session) (review : core_rs.review.Review) (told : Told) :
    Prop where
  now : Follows s review told
  all : ∀ s' ∈ seen, Follows s' review told
  before : ∀ n ≤ s.position.val, ∃ s' ∈ seen, s'.position.val = n

theorem history_new (h : IsReview review p t spent ds)
    (r : Reviewable bytes (Meaning.wallet review.wallet) p t spent ds) {s : Session}
    (made : Session.new review = ok (.Ok s)) :
    History s [s] review (tells t (spent.map (·.1)) ds) := by
  obtain ⟨ answer, e, s', rfl, first, follows ⟩ := comes_back (new_session_spec h r)
  obtain rfl : s' = s := by simpa using e.symm.trans made
  exact ⟨ follows, by simpa using follows, fun n le => ⟨ s', by simp, by omega ⟩ ⟩

theorem history_press {s s' : Session} {seen : List Session} {told : Told}
    {key : core_rs.session.Key} (h : History s seen review told)
    (pressed : Session.press s key = ok (.Reading s')) : History s' (s' :: seen) review told := by
  obtain ⟨ answer, e, h' ⟩ := comes_back (press_spec h.now key)
  obtain rfl := Result.ok_injective (e.symm.trans pressed)
  refine ⟨ h'.1, List.forall_mem_cons.mpr ⟨ h'.1, h.all ⟩, fun n le => ?_ ⟩
  by_cases now : n = s'.position.val
  · exact ⟨ s', List.mem_cons_self, now.symm ⟩
  · obtain ⟨ s'', mem, e ⟩ := h.before n (by have := h'.2; omega)
    exact ⟨ s'', List.mem_cons_of_mem _ mem, e ⟩

theorem told_plain {w : Wallet} (r : Reviewable bytes w p t spent ds) :
    ∀ o ∈ (tells t (spent.map (·.1)) ds).outputs, Destination.Plain o.2 := by
  rintro ⟨ a, d ⟩ mem
  obtain ⟨ i, lt, e ⟩ := List.getElem_of_mem (List.of_mem_zip mem).2
  obtain ⟨ m, o, goes ⟩ :
      ∃ m o, GoesTo w (spent.map (·.2.path)) m o d := by
    have := (List.forall₂_iff_get.mp r.goesTo).2 i (by rw [r.goesTo.length_eq]; exact lt) lt
    simp only [List.get_eq_getElem, e] at this
    exact ⟨ _, _, this ⟩
  rcases d with _ | _ | _ | _
  · trivial
  · obtain ⟨ _, -, -, -, h ⟩ := goes; exact address_no_slash h
  · exact address_no_slash goes.2
  · trivial

theorem told_fits (h : IsReview review p t spent ds)
    (r : Reviewable bytes (Meaning.wallet review.wallet) p t spent ds) :
    ∀ page ∈ (tells t (spent.map (·.1)) ds).pages, Fits page := by
  have facts := about h r
  refine all_fit facts.few ?_ facts.possible.1 facts.possible.2.1 facts.possible.2.2 r.heightOnly
  rintro ⟨ a, d ⟩ mem
  obtain ⟨ o, in_t, rfl ⟩ := List.mem_map.mp (List.of_mem_zip mem).1
  have : o.amount ≤ total t.outputs := List.le_sum_of_mem (List.mem_map_of_mem in_t)
  exact this.trans (r.covered.trans r.possible)

end Proofs.Pages
