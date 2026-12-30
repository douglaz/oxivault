import OxivaultSigner.Proofs.Updater

/-!
# The way back: theorems about the updater

`Meaning/Updater.lean` says what a row of calls is, and `Spec/Firmware.lean` what a firmware file is. The
hardware, the boot program, and whoever makes the calls are not part of these theorems.
-/

open Aeneas Aeneas.Std Result
open Spec.Firmware
open core_rs.updater (Updater Login Install)
open core_rs.image (Image Verifier)
open core.result.Result (Ok Err)
open Meaning (bytes)
open Meaning.Updater

namespace Theorems

variable {model : core_rs.image.Model} {V : Type} {inst : Verifier V} {verifier : V} {calls : List Call} {u : Updater}

/-- What is assumed about the verifier can hold: one that accepts exactly the signatures does it. -/
theorem verifier_law_can_hold : ∃ (V : Type) (inst : Verifier V) (verifier : V),
    VerifierLaw inst verifier := by
  classical
  refine ⟨ Unit, ⟨ fun _ key digest signature => ok (decide (SignedBy
    (Spec.ofBigEndian (bytes (key.val.take 32)), Spec.ofBigEndian (bytes (key.val.drop 32)))
    (bytes digest.val) (bytes signature.val))) ⟩, (), ⟨ ?_ ⟩ ⟩
  intro key digest signature
  simp

/-- U1. After every row of calls, every call comes back: none of them can crash or run for ever. -/
theorem u1_returns (law : VerifierLaw inst verifier) (run : Run inst verifier model calls u) :
    (∀ size, ∃ r, Updater.open u size = ok r) ∧
    (∀ piece words, ∃ r, Updater.take u piece words = ok r) ∧
    (∃ r, Updater.close u = ok r) ∧
    (∀ piece, ∃ r, Updater.read_back u piece = ok r) ∧
    (∃ r, Updater.check inst u model verifier = ok r) ∧
    (∀ left, ∃ r, Updater.agree u left = ok r) ∧
    (∃ r, Updater.use_one u = ok r) ∧
    (∀ first second, ∃ r, Updater.typed u first second = ok r) ∧
    (∀ right left, ∃ r, Updater.answered u right left = ok r) ∧
    (∃ r, Updater.confirm u = ok r) ∧
    (∃ r, Updater.cancel u = ok r) ∧
    (∃ r, Updater.new = ok r) ∧ (∃ r, Updater.stored u = ok r) ∧
    (∃ r, Updater.impl.step u = ok r) ∧ (∃ r, Updater.impl.left u = ok r) ∧
    (∀ image, ∃ r, Image.official image = ok r) ∧
    (∀ image date, ∃ r, Image.older_than image date = ok r) := by
  have h := (Proofs.run_story inst verifier law run).1
  have back {α : Type} {call : Result α} {P : α → Prop} (h : call ⦃ P ⦄) : ∃ r, call = ok r :=
    let ⟨ r, e, _ ⟩ := Proofs.comes_back h
    ⟨ r, e ⟩
  exact ⟨ fun size => back (Proofs.open_story (model := model) calls u size),
    fun piece words => back (Proofs.take_story calls u piece words h), back (Proofs.close_story calls u h),
    fun piece => back (Proofs.read_back_story calls u piece h),
    back (Proofs.check_story inst verifier law calls u h),
    fun left => back (Proofs.agree_story calls u left h), back (Proofs.use_one_story calls u h),
    fun first second => back (Proofs.typed_spec u first second),
    fun right left => back (Proofs.answered_story calls u right left h),
    back (Proofs.confirm_spec calls u h), back (Proofs.cancel_spec u),
    back Proofs.new_updater_spec, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, ⟨ _, rfl ⟩, fun _ => ⟨ _, rfl ⟩,
    fun _ _ => by simp only [Image.older_than, lift, Std.bind_ok]; exact ⟨ _, rfl ⟩ ⟩

/-- U1. The end of a file is accepted if and only if the file came in from its first to its last byte and
holds an image. -/
theorem u1_exact (law : VerifierLaw inst verifier) (run : Run inst verifier model calls u)
    (reading : u.step = .File) : ∃ answer u', Updater.close u = ok (answer, u') ∧
      (answer = Ok () ↔ (file calls).2.length = (file calls).1 ∧ ∃ image, Holds (file calls).2 image) := by
  obtain ⟨ ⟨ answer, u' ⟩, e, h ⟩ :=
    Proofs.comes_back (Proofs.close_story calls u (Proofs.run_story inst verifier law run).1)
  exact ⟨ answer, u', e, h.2 reading ⟩

/-- U1. A file holds no two images. -/
theorem u1_one_image {file image other : List UInt8} (h : Holds file image) (h' : Holds file other) :
    image = other := (Proofs.holds_contained h).trans (Proofs.holds_contained h').symm

/-- U2. However the file is cut into pieces, at every moment the words that came out are the ones of the
image so far, each once, one after the other from the start of the staging area on. -/
theorem u2_stores (law : VerifierLaw inst verifier) (run : Run inst verifier model calls u)
    (reading : u.step = .File) : ∃ before size takes, calls = before ++ .opened size :: takes ∧
      Takes takes ∧ ∃ image, image = ((given takes).take (size - 16)).drop 293 ∧
        stored takes = layout image (image.length / 4) := by
  have h := (Proofs.run_story inst verifier law run).1
  simp only [Proofs.Story, reading] at h
  obtain ⟨ before, size, takes, e, ht, _, _, hl ⟩ := h
  exact ⟨ before, size, takes, e, ht, _, rfl, hl ⟩

theorem layout_bytes (image : List UInt8) (n : Nat) (h : 4 * n ≤ image.length) :
    (layout image n).flatMap (·.2) = image.take (4 * n) := by
  induction n with
  | zero => simp [layout]
  | succ n ih =>
    have := ih (by omega)
    rw [layout] at this ⊢
    rw [List.range_succ, List.map_append, List.flatMap_append, this]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, part]
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, List.take_add]

/-- U2. What such a layout is: every word is at a multiple of four in the staging area, 4 bytes long and
right behind the one before, and together they are the image. -/
theorem u2_layout {image : List UInt8} (whole : 4 ∣ image.length) (fits : image.length ≤ 0x1E0000) :
    (∀ i < image.length / 4, ∃ word, (layout image (image.length / 4))[i]? = some (start + 4 * i, word) ∧
      word.length = 4) ∧
    (∀ w ∈ layout image (image.length / 4), 4 ∣ w.1 ∧ start ≤ w.1 ∧ w.1 + 4 ≤ room) ∧
    (layout image (image.length / 4)).flatMap (·.2) = image := by
  refine ⟨ fun i lt => ⟨ part image (4 * i) 4, ?_, Proofs.part_length _ _ _ (by omega) ⟩, ?_, ?_ ⟩
  · rw [layout, List.getElem?_map, List.getElem?_range lt]; rfl
  · intro w hw
    obtain ⟨ i, hi, rfl ⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hi
    simp only [start, room]
    refine ⟨ ⟨ 0x100000 + i, by omega ⟩, by omega, by omega ⟩
  · rw [layout_bytes _ _ (by omega), List.take_of_length_le (by omega)]

/-- U3, the headline. If the updater asks the boot program to install something, then this happened, in this
order: a file was opened and came in whole; every word of its image went out to its place; the memory was
read back and what came back is this image; it may start on the device named by `model`, and a key that
the boot program knows has signed it; the user read what it is and agreed; a PIN was right; and the user confirmed. The
request names the distance from the start of the memory, not an address, and the image has room there. -/
theorem u3_install (law : VerifierLaw inst verifier) (run : Run inst verifier model calls u) {request : Install}
    {u' : Updater} (confirmed : Updater.confirm u = ok (Ok request, u')) :
    ∃ ready back said left tries first second login now,
      calls = ready ++ .agreed left :: tries ++ [.typed first second login, .answered true now] ∧
      Ready model ready back said ∧ Tries tries ∧
      request.start.val = start ∧ request.length.val = back.length ∧
      request.start.val < 8 * 1024 * 1024 ∧ request.start.val + request.length.val ≤ room := by
  have h := (Proofs.run_story inst verifier law run).1
  have c := Proofs.confirm_spec calls u h
  simp only [confirmed, WP.spec_ok, WP.uncurry'_pair] at c
  rcases c with ⟨ _, c ⟩ | ⟨ _, e, no ⟩
  swap
  · simp at no
  obtain ⟨ at_, hs, hl ⟩ := c request rfl
  simp only [Proofs.Story, at_] at h
  obtain ⟨ before, f, s, l, now, e, ready, back, said, left, tries, hr, len, e', ht ⟩ := h
  have long : back.length ≤ 0x1E0000 := by
    obtain ⟨ _, _, _, _, _, _, _, _, _, _, _, _, _, sound ⟩ := hr
    exact sound.device.longest
  have hl : request.length.val = back.length := by rw [hl]; exact len
  refine ⟨ ready, back, said, left, tries, f, s, l, now, by rw [e, e'], hr, ht, hs, hl, ?_, ?_ ⟩
  · rw [hs]; decide
  · rw [hs, hl]; simp only [start, room]; omega

/-- U4. Every PIN that comes out for the boot program is one that was typed since the last failure. Right
before it the updater learned how many attempts are left, and if they are fewer than 8, the user agreed to
this one attempt. -/
theorem u4_login (law : VerifierLaw inst verifier) (run : Run inst verifier model calls u)
    {before after : List Call} {first second login : List UInt8}
    (attempt : calls = before ++ .typed first second login :: after) :
    (∃ front asked, before = front ++ asked ∧ Allowed asked) ∧ IsPart first ∧ IsPart second ∧
      login = first ++ [0x2D] ++ second :=
  (Proofs.run_story inst verifier law run).2 before first second login after attempt

end Theorems
