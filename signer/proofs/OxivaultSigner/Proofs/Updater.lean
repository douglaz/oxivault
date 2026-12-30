import OxivaultSigner.Proofs.Storing

/-! # Every call to the updater, in every state that calls can bring it to -/

open Aeneas Aeneas.Std Result
open Spec Spec.Firmware
open core_rs.updater (Updater Stores Login Step)
open core_rs.image (Reading Image Verifier)
open core.result.Result (Ok Err)
open Meaning (bytes byte)
open Meaning.Updater
open Proofs.Derive (copy_whole)

namespace Proofs

/-! ## What the updater knows in each state -/

/-- Every PIN was typed after the number of attempts was known, and with few of them the user agreed. -/
def Asked (calls : List Call) : Prop :=
  ∀ before f s l after, calls = before ++ .typed f s l :: after →
    (∃ front asked, before = front ++ asked ∧ Allowed asked) ∧ IsPart f ∧ IsPart s ∧
      l = f ++ [0x2D] ++ s

/-- The user wants the image, and so far every PIN was wrong. -/
def Trying (model : core_rs.image.Model) (calls : List Call) (u : Updater) : Prop :=
  ∃ ready back said left tries, Ready model ready back said ∧ u.back.length.val = back.length ∧
    calls = ready ++ .agreed left :: tries ∧ Tries tries

def Story (model : core_rs.image.Model) (calls : List Call) (u : Updater) : Prop :=
  match u.step with
  | .Idle => True
  | .File => ∃ before size takes, calls = before ++ .opened size :: takes ∧ Takes takes ∧
      size ≤ around + 0x1E0000 ∧ Filing u size (given takes) ∧
      stored takes = layout (inside (given takes) size) ((inside (given takes) size).length / 4)
  | .Memory => ∃ before size takes reads, calls = before ++ .opened size :: takes ++ .closed :: reads ∧
      Takes takes ∧ Returns reads ∧ size ≤ around + 0x1E0000 ∧ (given takes).length = size ∧
      Holds (given takes) (contained (given takes)) ∧
      stored takes = layout (contained (given takes)) ((contained (given takes)).length / 4) ∧
      Read u.sent (contained (given takes)) ∧ Read u.back (returned reads) ∧
      (returned reads).length ≤ (contained (given takes)).length
  | .Image => ∃ back said, Ready model calls back said ∧ u.back.length.val = back.length
  | .Few => Trying model calls u ∧ u.left.val < few ∧ ∃ front c, calls = front ++ [c] ∧ Left c u.left.val
  | .Pin => Trying model calls u ∧ ∃ front asked, calls = front ++ asked ∧ Allowed asked
  | .Login => ∃ before f s l, calls = before ++ [.typed f s l] ∧ Trying model before u
  | .Confirm => ∃ before f s l left, calls = before ++ [.typed f s l, .answered true left] ∧
      Trying model before u

variable {model : core_rs.image.Model}

/-! ## Small calls -/

@[step]
theorem step_ne_spec (a b : Step) :
    core.cmp.PartialEq.ne.trait_default core_rs.updater.Step.Insts.CoreCmpPartialEqStep a b
      ⦃ r => r = true ↔ a ≠ b ⦄ := by
  cases a <;> cases b <;>
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core_rs.updater.Step.Insts.CoreCmpPartialEqStep.eq, core_rs.updater.Step.read_discriminant]

@[step]
theorem new_updater_spec : Updater.new ⦃ u => u.step = .Idle ∧ Read u.sent [] ∧ Read u.back [] ⦄ := by
  have hh := head_val
  have ht := tail_val
  unfold Updater.new
  step as ⟨ i, hi ⟩
  step as ⟨ i1, hi1 ⟩
  step with new_unwrapper_spec i1 (by rw [hi1, UScalar.cast_val_eq, hi, hh, ht]; decide) as ⟨ u, hu ⟩
  step as ⟨ r, hr ⟩
  exact ⟨ hr, hr ⟩

@[step]
theorem cancel_spec (u : Updater) :
    Updater.cancel u ⦃ u' => u'.step = .Idle ∧ Read u'.sent [] ∧ Read u'.back [] ⦄ := new_updater_spec

theorem idle {calls : List Call} {u : Updater} (h : u.step = .Idle) : Story model calls u := by
  simp [Story, h]

/-! ## Each call -/

/-- A refused call that changes nothing. -/
theorem refused {T E : Type} {calls : List Call} {u : Updater} (h : Story model calls u) (e : E)
    (call : T → Call) : Story model (calls ++ record (.Err e : core.result.Result T E) call) u := by
  simpa [record] using h

theorem open_story (calls : List Call) (u : Updater) (size : U32) :
    Updater.open u size ⦃ answer u' => Story model (calls ++ record answer fun _ => .opened size.val) u' ⦄ := by
  have hh := head_val
  have ht := tail_val
  have hs : core_rs.image.SHORTEST.val = 0x40000 := by unfold core_rs.image.SHORTEST; rfl
  have hl : core_rs.image.LONGEST.val = 0x1E0000 := by unfold core_rs.image.LONGEST; rfl
  unfold Updater.open
  step as ⟨ u1, h1, h_sent, h_back ⟩
  step as ⟨ i, hi ⟩
  step as ⟨ a, ha ⟩
  have ha : a.val = 309 := by rw [ha, UScalar.cast_val_eq, hi, hh, ht]; rfl
  step as ⟨ i1, hi1 ⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact idle h1
  · rename_i short
    step as ⟨ i2, hi2 ⟩
    split
    · simp only [WP.spec_ok, WP.uncurry'_pair]
      exact idle h1
    · rename_i long
      have short : 309 + 0x40000 ≤ size.val := by scalar_tac
      have long : size.val ≤ 309 + 0x1E0000 := by scalar_tac
      step with new_unwrapper_spec size (by simp only [around]; omega) as ⟨ f, hf, h_size ⟩
      have none_ : inside [] size.val = [] := by simp [inside]
      refine ⟨ calls, size.val, [], by simp [record], by simp [Takes], long,
        ⟨ hf, by rw [h_size], ?_, ?_, h_back ⟩, ?_ ⟩
      · simpa [given, none_] using h_sent
      · simp [given, none_, bytes]
      · simp [given, none_, stored, layout]

theorem agree_story (calls : List Call) (u : Updater) (left : U32) (h : Story model calls u) :
    Updater.agree u left ⦃ answer u' => Story model (calls ++ record answer fun _ => .agreed left.val) u' ⦄ := by
  have hf : core_rs.updater.FEW.val = few := by unfold core_rs.updater.FEW; rfl
  unfold Updater.agree
  step as ⟨ b, hb ⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact refused h _ _
  · rename_i no
    have at_ : u.step = .Image := by simpa [hb] using no
    simp only [Story, at_] at h
    obtain ⟨ back, said, ready, len ⟩ := h
    have trying (u' : Updater) (e : u'.back = u.back) : Trying model (calls ++ [.agreed left.val]) u' :=
      ⟨ calls, back, said, left.val, [], ready, by rw [e]; exact len, by simp, by simp [Tries] ⟩
    unfold Updater.ask
    split
    · simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair, record]
      exact ⟨ trying _ rfl, by scalar_tac, calls, _, rfl, .first _ ⟩
    · simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair, record]
      exact ⟨ trying _ rfl, calls, _, rfl, .many (.first _) (by scalar_tac) ⟩

theorem use_one_story (calls : List Call) (u : Updater) (h : Story model calls u) :
    Updater.use_one u ⦃ answer u' => Story model (calls ++ record answer fun _ => .risked) u' ⦄ := by
  unfold Updater.use_one
  step as ⟨ b, hb ⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact refused h _ _
  · rename_i no
    have at_ : u.step = .Few := by simpa [hb] using no
    simp only [Story, at_] at h
    obtain ⟨ ⟨ ready, back, said, left, tries, hr, len, e, ht ⟩, lt, front, c, e', hc ⟩ := h
    simp only [WP.spec_ok, WP.uncurry'_pair, record]
    refine ⟨ ⟨ ready, back, said, left, tries ++ [.risked], hr, len, by simp [e], ?_ ⟩, front,
      [c, .risked], by simp [e'], .risked hc lt ⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ht x hx
    · exact .inl (by simpa using hx)

theorem answered_story (calls : List Call) (u : Updater) (right : Bool) (left : U32)
    (h : Story model calls u) : Updater.answered u right left ⦃ answer u' =>
      Story model (calls ++ record answer fun _ => .answered right left.val) u' ⦄ := by
  have hf : core_rs.updater.FEW.val = few := by unfold core_rs.updater.FEW; rfl
  unfold Updater.answered
  step as ⟨ b, hb ⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact refused h _ _
  · rename_i no
    have at_ : u.step = .Login := by simpa [hb] using no
    simp only [Story, at_] at h
    obtain ⟨ before, f, s, l, e, trying ⟩ := h
    split
    · rename_i yes
      simp only [WP.spec_ok, WP.uncurry'_pair, record]
      exact ⟨ before, f, s, l, left.val, by simp [e, yes], trying ⟩
    · rename_i no
      have no : right = false := by simpa using no
      subst no
      obtain ⟨ ready, back, said, n, tries, hr, len, e', ht ⟩ := trying
      have trying (u' : Updater) (same : u'.back = u.back) :
          Trying model (calls ++ [.answered false left.val]) u' := by
        refine ⟨ ready, back, said, n, tries ++ [.typed f s l, .answered false left.val], hr,
          by rw [same]; exact len, by simp [e, e'], ?_ ⟩
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ht x hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact .inr (.inl ⟨ f, s, l, rfl ⟩)
          · exact .inr (.inr ⟨ left.val, by simpa using hx ⟩)
      unfold Updater.ask
      split
      · simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair, record]
        exact ⟨ trying _ rfl, by scalar_tac, calls, _, rfl, .wrong _ ⟩
      · simp only [Std.bind_ok, WP.spec_ok, WP.uncurry'_pair, record]
        exact ⟨ trying _ rfl, calls, _, rfl, .many (.wrong _) (by scalar_tac) ⟩

theorem confirm_spec (calls : List Call) (u : Updater) (h : Story model calls u) :
    Updater.confirm u ⦃ answer u' => u'.step = .Idle ∧ (∀ i, answer = .Ok i → u.step = .Confirm ∧
      i.start.val = Firmware.start ∧ i.length = u.back.length) ∨ u' = u ∧ ∃ e, answer = .Err e ⦄ := by
  have hs : core_rs.updater.START.val = Firmware.start := by unfold core_rs.updater.START; rfl
  unfold Updater.confirm
  step as ⟨ b, hb ⟩
  split
  · simp
  · rename_i no
    have at_ : u.step = .Confirm := by simpa [hb] using no
    step as ⟨ u1, h1 ⟩
    left
    exact ⟨ h1, by rintro _ ⟨ ⟩; exact ⟨ at_, hs, rfl ⟩ ⟩

/-! ## The file -/

theorem inside_grows (file more : List UInt8) (size : Nat) :
    ∃ t, inside (file ++ more) size = inside file size ++ t := by
  unfold inside
  rw [List.take_append, List.drop_append]
  exact ⟨ _, rfl ⟩

/-- The words of one piece follow the ones before it. -/
theorem layout_grows {words : Array U32 128#usize} {s : Stores} {image more : List UInt8}
    (start : s.start.val = Firmware.start + 4 * (image.length / 4))
    (out : Out words s.count (image.length / 4) (image ++ more)) :
    layout image (image.length / 4) ++ Meaning.Updater.stores s words.val =
      layout (image ++ more) ((image ++ more).length / 4) := by
  have room : s.count.val ≤ 128 := by
    by_contra no
    have := out.words 128 (by omega)
    rw [List.getElem?_eq_none (by simp)] at this
    simp at this
  rw [layout, layout, ← out.number, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [part_more _ _ _ _ (by omega)]
  · apply List.ext_getElem?
    intro j
    simp only [Meaning.Updater.stores, List.getElem?_mapIdx, List.getElem?_map, List.getElem?_take]
    split
    · rename_i lt
      have := out.words j lt
      rw [List.getElem?_range lt]
      rw [List.getElem?_eq_getElem (by simp; omega)] at this ⊢
      simp only [Option.map_some, Option.some.injEq] at this
      simp only [Option.map_some, Function.comp, start, this]
      congr 2; omega
    · rename_i ge
      rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem take_story (calls : List Call) (u : Updater) (piece : Slice U8) (words : Array U32 128#usize)
    (h : Story model calls u) : Updater.take u piece words ⦃ answer u' words' =>
      Story model (calls ++ record answer fun s => .took (bytes piece.val) (stores s words'.val)) u' ⦄ := by
  have hs : core_rs.updater.START.val = Firmware.start := by unfold core_rs.updater.START; rfl
  have hp : core_rs.updater.PIECE.val = 512 := by unfold core_rs.updater.PIECE; rfl
  unfold Updater.take
  step as ⟨ b, hb ⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact refused h _ _
  rename_i no
  have at_ : u.step = .File := by simpa [hb] using no
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact refused h _ _
  rename_i short
  simp only [Story, at_] at h
  obtain ⟨ before, size, takes, e, ht, most, hf, hl ⟩ := h
  have short : piece.val.length ≤ 512 := by scalar_tac
  step as ⟨ n, hn ⟩
  have hn : n.val = piece.val.length := by
    rw [hn, UScalar.cast_val_eq, Slice.len_val, Slice.length, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt short (by decide)
  have taken := hf.took.taken
  have whole := hf.whole
  have fits := hf.took.most
  unfold core_rs.unwrapping.Unwrapper.missing
  step as ⟨ m, hm, _ ⟩
  split
  · step as ⟨ u1, h1 ⟩
    exact idle h1
  rename_i room
  have room : (given takes).length + piece.val.length ≤ size := by scalar_tac
  have len := inside_length (given takes) size
  have sent := hf.sent.length
  simp only [around] at most
  step as ⟨ r, hr ⟩
  step as ⟨ k, hk, _ ⟩
  have s0 : Firmware.start = 4194304 := rfl
  step as ⟨ start, h_start ⟩
  · scalar_tac
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  generalize h_iter : (⟨ piece, 0 ⟩ : core.slice.iter.Iter U8) = iter
  have rest_ : rest iter = bytes piece.val := by rw [← h_iter]; rfl
  have n_rest : (rest iter).length = piece.val.length := by rw [rest_]; simp [bytes]
  have none_yet : Out words 0#usize ((inside (given takes) size).length / 4)
      (inside (given takes) size) := ⟨ rfl, fun j lt => absurd lt (by simp) ⟩
  have fits' : (given takes).length + (rest iter).length ≤ size := by omega
  have few' : (inside (given takes) size).length + (rest iter).length ≤
      4 * ((inside (given takes) size).length / 4) + 3 + 512 := by omega
  step with take_loop_spec iter u words 0#usize size ((inside (given takes) size).length / 4)
    (given takes) hf fits' none_yet few' as ⟨ u1, words1, count, a, b', c ⟩
  obtain ⟨ t, grows ⟩ := inside_grows (given takes) (rest iter) size
  have now : given (takes ++ [.took (bytes piece.val) (stores ⟨ start, count ⟩ words1.val)]) =
      given takes ++ rest iter := by simp [given, rest_]
  simp only [Story, b', at_, record]
  refine ⟨ before, size, _, by rw [e]; simp; rfl, ?_, by simpa only [around] using most, by rw [now]; exact a, ?_ ⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ht x hx
    · exact ⟨ _, _, by simpa using hx ⟩
  · rw [now, grows]
    rw [grows] at c
    rw [← layout_grows (s := ⟨ start, count ⟩) (by simp only [h_start, hs]; omega) c, ← hl]
    simp [stored]

/-- A whole file, seen from its image. -/
theorem inside_whole {file : List UInt8} {size : Nat} (h : file.length = size) :
    inside file size = contained file := by
  have a : around = 309 := rfl
  rw [inside, contained, part, ← h, List.drop_take, a, Nat.sub_sub]

theorem file_takes (takes : List Call) (h : Takes takes) (now : Nat × List UInt8) :
    takes.foldl reading now = (now.1, now.2 ++ given takes) := by
  induction takes generalizing now with
  | nil => simp [given]
  | cons c takes ih =>
    obtain ⟨ p, w, rfl ⟩ := h c (by simp)
    rw [List.foldl_cons, ih fun x hx => h x (by simp [hx])]
    simp [given, reading]

theorem file_opened (before takes : List Call) (size : Nat) (h : Takes takes) :
    file (before ++ .opened size :: takes) = (size, given takes) := by
  rw [file, List.foldl_append, List.foldl_cons, file_takes takes h]
  rfl

theorem close_story (calls : List Call) (u : Updater) (h : Story model calls u) :
    Updater.close u ⦃ answer u' => Story model (calls ++ record answer fun _ => .closed) u' ∧
      (u.step = .File → (answer = .Ok () ↔ (file calls).2.length = (file calls).1 ∧
        ∃ image, Holds (file calls).2 image)) ⦄ := by
  unfold Updater.close
  step as ⟨ b, hb ⟩
  split
  · rename_i yes
    simp only [WP.spec_ok, WP.uncurry'_pair]
    exact ⟨ refused h _ _, fun at_ => absurd at_ (hb.mp yes) ⟩
  rename_i no
  have at_ : u.step = .File := by simpa [hb] using no
  simp only [Story, at_] at h
  obtain ⟨ before, size, takes, e, ht, most, hf, hl ⟩ := h
  have taken := hf.took.taken
  have whole := hf.whole
  step with file_end_spec u.file _ hf.took as ⟨ r, hr ⟩
  rw [whole] at hr
  split
  · rename_i v
    obtain ⟨ full, holds ⟩ := hr.mp rfl
    have same := inside_whole full
    simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨ ?_, fun _ => ⟨ fun _ => ?_, fun _ => trivial ⟩ ⟩
    rotate_left
    · rw [e, file_opened _ _ _ ht]; exact ⟨ full, _, holds ⟩
    simp only [Story, record]
    refine ⟨ before, size, takes, [], by simp [e], ht, by simp [Returns], most, full, holds, ?_, ?_,
      by simpa [returned] using hf.back, by simp [returned] ⟩
    · rw [← same]; exact hl
    · rw [← same]; exact hf.sent
  · rename_i v
    step as ⟨ u1, h1 ⟩
    refine ⟨ idle h1, fun _ => ⟨ by simp, ?_ ⟩ ⟩
    rw [e, file_opened _ _ _ ht]
    rintro ⟨ full, image, holds ⟩
    have := hr.mpr ⟨ full, holds_contained holds ▸ holds ⟩
    simp at this

theorem read_back_loop_spec (iter : core.slice.iter.Iter U8) (r : Reading) (image : List UInt8)
    (h : Read r image) (room : image.length + (rest iter).length < 2 ^ 32) :
    Updater.read_back_loop iter r ⦃ r' => Read r' (image ++ rest iter) ⦄ := by
  unfold Updater.read_back_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, h1, h2 ⟩ | ⟨ hge, rfl ⟩
  · simp only
    have first : rest iter = byte iter.slice.val[iter.i] :: rest iter' := by
      rw [rest, rest, h1, h2, List.drop_eq_getElem_cons hlt]; rfl
    rw [first, List.length_cons] at room
    step with reading_add_spec r _ image h (by omega) as ⟨ r1, hr1 ⟩
    have := read_back_loop_spec iter' r1 _ hr1 (by simp; omega)
    rw [first, List.append_cons]
    exact this
  · have none_ : rest iter = [] := by rw [rest, List.drop_eq_nil_of_le hge]; rfl
    simp only [WP.spec_ok]
    rw [none_, List.append_nil]
    exact h
termination_by iter.slice.val.length - iter.i
decreasing_by rw [h1, h2]; omega

theorem read_back_story (calls : List Call) (u : Updater) (piece : Slice U8) (h : Story model calls u) :
    Updater.read_back u piece ⦃ answer u' =>
      Story model (calls ++ record answer fun _ => .read (bytes piece.val)) u' ⦄ := by
  have hp : core_rs.updater.PIECE.val = 512 := by unfold core_rs.updater.PIECE; rfl
  unfold Updater.read_back
  step as ⟨ b, hb ⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact refused h _ _
  rename_i no
  have at_ : u.step = .Memory := by simpa [hb] using no
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact refused h _ _
  rename_i short
  simp only [Story, at_] at h
  obtain ⟨ before, size, takes, reads, e, ht, hr, most, whole, holds, hl, h_sent, h_back, fits ⟩ := h
  have short : piece.val.length ≤ 512 := by scalar_tac
  step as ⟨ n, hn ⟩
  have hn : n.val = piece.val.length := by
    rw [hn, UScalar.cast_val_eq, Slice.len_val, Slice.length, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt short (by decide)
  have l_sent := h_sent.length
  have l_back := h_back.length
  step as ⟨ m, hm, _ ⟩
  split
  · step as ⟨ u1, h1 ⟩
    exact idle h1
  rename_i room
  have room : (returned reads).length + piece.val.length ≤ (contained (given takes)).length := by
    scalar_tac
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  generalize h_iter : (⟨ piece, 0 ⟩ : core.slice.iter.Iter U8) = iter
  have rest_ : rest iter = bytes piece.val := by rw [← h_iter]; rfl
  have n_rest : (rest iter).length = piece.val.length := by rw [rest_]; simp [bytes]
  step with read_back_loop_spec iter u.back _ h_back (by scalar_tac) as ⟨ r, hr' ⟩
  have now : returned (reads ++ [.read (bytes piece.val)]) = returned reads ++ rest iter := by
    simp [returned, rest_]
  simp only [Story, at_, record]
  refine ⟨ before, size, takes, reads ++ [.read (bytes piece.val)], by rw [e]; simp, ht, ?_, most, whole,
    holds, hl, h_sent, by rw [now]; exact hr', by rw [now]; simp; omega ⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hr x hx
  · exact ⟨ _, by simpa using hx ⟩

/-- An image is its signed part with the signature in its place. -/
theorem signed_and_signature {image : List UInt8} (h : 0x4000 ≤ image.length) :
    image = (signed image).take 0x3FC0 ++ signature image ++ (signed image).drop 0x3FC0 := by
  have n : (image.take 0x3FC0).length = 0x3FC0 := by simp; omega
  rw [signed, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
    signature, part, List.append_assoc]
  conv_lhs => rw [← List.take_append_drop 0x3FC0 image, ← List.take_append_drop 64 (image.drop 0x3FC0),
    List.drop_drop]

theorem same_image {a b : Reading} {x y : List UInt8} (ha : Read a x) (hb : Read b y)
    (len : x.length = y.length) (header : bytes a.header.val = bytes b.header.val)
    (hash : digest x = digest y) (whole : 0x4000 ≤ x.length) : Same x y := by
  by_cases e : signed x = signed y
  · left
    have s : signature x = signature y := by
      have hx := header_part ha 64 64 (by omega) whole
      have hy := header_part hb 64 64 (by omega) (len ▸ whole)
      rw [signature, signature]
      exact hx.symm.trans (header ▸ hy)
    rw [signed_and_signature whole, signed_and_signature (len ▸ whole : 0x4000 ≤ y.length), e, s]
  · exact .inr ⟨ len, e, hash ⟩

theorem check_story {V : Type} (inst : Verifier V) (verifier : V) (law : VerifierLaw inst verifier)
    (calls : List Call) (u : Updater) (h : Story model calls u) :
    Updater.check inst u model verifier ⦃ answer u' => Story model (calls ++ record answer .checked) u' ⦄ := by
  unfold Updater.check
  step as ⟨ b, hb ⟩
  split
  · simp only [WP.spec_ok, WP.uncurry'_pair]
    exact refused h _ _
  rename_i no
  have at_ : u.step = .Memory := by simpa [hb] using no
  simp only [Story, at_] at h
  obtain ⟨ before, size, takes, reads, e, ht, hr, most, whole, holds, hl, h_sent, h_back, fits ⟩ := h
  have checked : Updater.checked inst u model verifier ⦃ r => ∀ said, r = .Ok said →
      Same (returned reads) (contained (given takes)) ∧ Sound model (returned reads) said ⦄ := by
    unfold Updater.checked
    step with same_as_spec u.back u.sent _ _ h_back h_sent as ⟨ b1, hb1 ⟩
    split
    · rename_i yes
      obtain ⟨ len, header, hash ⟩ := hb1.mp yes
      step with image_spec u.back model _ h_back as ⟨ r, h_image ⟩
      cases r with
      | Err p => question_mark; simp
      | Ok said =>
        question_mark
        obtain ⟨ device, key_, known, length_, version, date, older, no_lock ⟩ := h_image said rfl
        have long := device.shortest
        step with signed_by_spec inst verifier law u.back _ h_back (by omega) said.key
          (by rw [key_]; exact known) as ⟨ b2, hb2 ⟩
        split
        · rename_i ok_
          simp only [WP.spec_ok]
          rintro _ ⟨ ⟩
          have sig := hb2 ok_
          refine ⟨ ?_, device, ⟨ known, by convert sig using 2; simp only [key_]; rfl ⟩, no_lock, key_, length_, version,
            date, older ⟩
          exact same_image h_back h_sent len header hash (by omega)
        · simp
    · simp
  step with checked as ⟨ r, hr' ⟩
  cases r with
  | Err p =>
    simp only
    step as ⟨ u1, h1 ⟩
    exact idle h1
  | Ok said =>
    obtain ⟨ same, sound ⟩ := hr' said rfl
    simp only [WP.spec_ok, WP.uncurry'_pair, Story, record]
    exact ⟨ _, said, ⟨ before, size, takes, reads, _, by rw [e], ht, hr, whole, holds, hl, rfl, same,
      sound ⟩, h_back.length ⟩

/-! ## The PIN -/

theorem is_part_loop_spec (iter : core.slice.iter.Iter U8) (all : Bool) :
    core_rs.updater.is_part_loop iter all ⦃ r =>
      r = true ↔ all = true ∧ ∀ d ∈ rest iter, 0x30 ≤ d ∧ d ≤ 0x39 ⦄ := by
  unfold core_rs.updater.is_part_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, h1, h2 ⟩ | ⟨ hge, rfl ⟩
  · simp only
    have first : rest iter = byte iter.slice.val[iter.i] :: rest iter' := by
      rw [rest, rest, h1, h2, List.drop_eq_getElem_cons hlt]; rfl
    have low (d : U8) : 0x30 ≤ byte d ↔ 48#u8 ≤ d := by
      rw [UInt8.le_iff_toNat_le]; exact Iff.rfl
    have high (d : U8) : byte d ≤ 0x39 ↔ d ≤ 57#u8 := by
      rw [UInt8.le_iff_toNat_le]; exact Iff.rfl
    rw [first]
    simp only [List.forall_mem_cons, low, high]
    split
    · split
      · apply WP.spec_mono (is_part_loop_spec iter' _)
        intro r hr
        rw [hr]
        simp_all
      · apply WP.spec_mono (is_part_loop_spec iter' _)
        intro r hr
        rw [hr]
        simp_all
    · apply WP.spec_mono (is_part_loop_spec iter' _)
      intro r hr
      rw [hr]
      simp_all
  · have none_ : rest iter = [] := by rw [rest, List.drop_eq_nil_of_le hge]; rfl
    simp [none_]
termination_by iter.slice.val.length - iter.i
decreasing_by all_goals (rw [h1, h2]; omega)

@[step]
theorem is_part_spec (digits : Slice U8) :
    core_rs.updater.is_part digits ⦃ r => r = true ↔ IsPart (bytes digits.val) ⦄ := by
  have len : (bytes digits.val).length = digits.val.length := by simp [bytes]
  unfold core_rs.updater.is_part
  simp only
  split
  · rename_i short
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => absurd h.1 (by rw [len]; scalar_tac)
  rename_i short
  split
  · rename_i long
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => absurd h.2.1 (by rw [len]; scalar_tac)
  rename_i long
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Std.bind_ok]
  apply WP.spec_mono (is_part_loop_spec _ _)
  intro r hr
  rw [hr, IsPart, len]
  have : rest ⟨ digits, 0 ⟩ = bytes digits.val := rfl
  rw [this]
  have a : 2 ≤ digits.val.length := by scalar_tac
  have b : digits.val.length ≤ 6 := by scalar_tac
  simp [a, b]

theorem set_slice (l s : List U8) (i : Nat) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  have : min s.length (l.length - i) = s.length := by omega
  simp [List.setSlice!, this]

/-- The two parts with a letter between them, written into an array one after the other. -/
theorem pin_bytes (l f s : List U8) (x : U8) (h : f.length + 1 + s.length ≤ l.length) :
    (((l.setSlice! 0 f).set f.length x).setSlice! (f.length + 1) s).take (f.length + 1 + s.length) =
      f ++ [x] ++ s := by
  have one : (l.setSlice! 0 f).set f.length x = f ++ [x] ++ l.drop (f.length + 1) := by
    rw [set_slice _ _ _ (by omega), List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_getElem_cons (by omega), List.set_append_right _ _ (le_refl _), Nat.sub_self,
      List.set_cons_zero]
    simp
  have n : (f ++ [x]).length = f.length + 1 := by simp
  rw [one, set_slice _ _ _ (by simp; omega), List.take_left' n]
  exact List.take_left' (by simp; omega)

theorem typed_spec (u : Updater) (first second : Slice U8) :
    Updater.typed u first second ⦃ answer u' => (∃ e, answer = .Err e ∧ u' = u) ∨
      ∃ l, answer = .Ok l ∧ u.step = .Pin ∧ u' = { u with step := .Login } ∧
        IsPart (bytes first.val) ∧ IsPart (bytes second.val) ∧
        login l = bytes first.val ++ [0x2D] ++ bytes second.val ⦄ := by
  unfold Updater.typed
  step as ⟨ b, hb ⟩
  split
  · simp
  rename_i no
  have at_ : u.step = .Pin := by simpa [hb] using no
  step as ⟨ b1, hb1 ⟩
  split
  swap
  · simp
  rename_i one
  step as ⟨ b2, hb2 ⟩
  split
  swap
  · simp
  rename_i two
  have p1 := hb1.mp one
  have p2 := hb2.mp two
  have l1 : first.val.length ≤ 6 := by have := p1.2.1; simpa [bytes] using this
  have l2 : second.val.length ≤ 6 := by have := p2.2.1; simpa [bytes] using this
  have n1 : first.len.val = first.val.length := by simp
  have n2 : second.len.val = second.val.length := by simp
  step as ⟨ s, back, hs, h_len, h_back ⟩
  rw [copy_whole _ _ _ (by simpa using h_len)]
  simp only [Std.bind_ok]
  step as ⟨ pin, h_pin ⟩
  step as ⟨ i3, hi3 ⟩
  step as ⟨ i5, hi5 ⟩
  step as ⟨ i7, hi7 ⟩
  step as ⟨ s2, back2, hs2, h_len2, h_back2 ⟩
  rw [copy_whole _ _ _ (by rw [show s2.val.length = i7.val - i3.val from h_len2]; omega)]
  simp only [Std.bind_ok]
  step as ⟨ i9, hi9 ⟩
  step as ⟨ i11, hi11 ⟩
  refine .inr ⟨ _, rfl, at_, p1, p2, ?_ ⟩
  simp only [login, h_back2, h_pin, Array.set_val_eq, h_back]
  rw [show i11.val = first.val.length + 1 + second.val.length by omega,
    show i3.val = first.val.length + 1 by omega, n1, pin_bytes _ _ _ _ (by simp; omega)]
  simp [bytes]
  rfl

theorem typed_story (calls : List Call) (u : Updater) (first second : Slice U8) (h : Story model calls u) :
    Updater.typed u first second ⦃ answer u' =>
      Story model (calls ++ record answer fun l => .typed (bytes first.val) (bytes second.val) (login l)) u' ∧
      ∀ l, answer = .Ok l → (∃ front asked, calls = front ++ asked ∧ Allowed asked) ∧
        IsPart (bytes first.val) ∧ IsPart (bytes second.val) ∧
        login l = bytes first.val ++ [0x2D] ++ bytes second.val ⦄ := by
  apply WP.spec_mono (typed_spec u first second)
  rintro ⟨ answer, u' ⟩ (⟨ e, rfl, rfl ⟩ | ⟨ l, rfl, at_, rfl, p1, p2, hl ⟩)
  · exact ⟨ refused h _ _, by simp ⟩
  · simp only [Story, at_] at h
    refine ⟨ ⟨ calls, _, _, _, rfl, ?_ ⟩, by rintro _ ⟨ ⟩; exact ⟨ h.2, p1, p2, hl ⟩ ⟩
    exact h.1

/-! ## Every row of calls -/

theorem asked_record {T E : Type} {calls : List Call} (h : Asked calls)
    (answer : core.result.Result T E) (call : T → Call)
    (new : ∀ v, answer = .Ok v → ∀ f s l, call v = .typed f s l →
      (∃ front asked, calls = front ++ asked ∧ Allowed asked) ∧ IsPart f ∧ IsPart s ∧
        l = f ++ [0x2D] ++ s) : Asked (calls ++ record answer call) := by
  intro before f s l after e
  cases answer with
  | Err e' => exact h before f s l after (by simpa [record] using e)
  | Ok v =>
    simp only [record] at e
    rcases List.eq_nil_or_concat after with rfl | ⟨ after', c, rfl ⟩
    · obtain ⟨ rfl, e' ⟩ := List.append_inj' e rfl
      exact new v rfl f s l (by simpa using e')
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
      exact h before f s l after' (List.append_inj' e rfl).1

/-- Both stories hold after every row of calls. -/
theorem run_story {V : Type} (inst : Verifier V) (verifier : V) (law : VerifierLaw inst verifier)
    {calls : List Call} {u : Updater} (run : Run inst verifier model calls u) :
    Story model calls u ∧ Asked calls := by
  induction run with
  | new h =>
    have := new_updater_spec
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ idle this.1, by intro b f s l a e; simp at e ⟩
  | @«open» calls u size answer u' _ h ih =>
    have := open_story (model := model) calls u size
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ this, asked_record ih.2 _ _ (by simp) ⟩
  | @take calls u piece words answer u' words' _ h ih =>
    have := take_story calls u piece words ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ this, asked_record ih.2 _ _ (by simp) ⟩
  | @close calls u answer u' _ h ih =>
    have := close_story calls u ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ this.1, asked_record ih.2 _ _ (by simp) ⟩
  | @read_back calls u piece answer u' _ h ih =>
    have := read_back_story calls u piece ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ this, asked_record ih.2 _ _ (by simp) ⟩
  | @check calls u answer u' _ h ih =>
    have := check_story inst verifier law calls u ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ this, asked_record ih.2 _ _ (by simp) ⟩
  | @agree calls u left answer u' _ h ih =>
    have := agree_story calls u left ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ this, asked_record ih.2 _ _ (by simp) ⟩
  | @use_one calls u answer u' _ h ih =>
    have := use_one_story calls u ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ this, asked_record ih.2 _ _ (by simp) ⟩
  | @typed calls u first second answer u' _ h ih =>
    have := typed_story calls u first second ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    refine ⟨ this.1, asked_record ih.2 _ _ fun v e f s l e' => ?_ ⟩
    injection e' with a b c
    subst a b c
    exact this.2 v e
  | @answered calls u right left answer u' _ h ih =>
    have := answered_story calls u right left ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    exact ⟨ this, asked_record ih.2 _ _ (by simp) ⟩
  | @confirm calls u answer u' _ h ih =>
    have := confirm_spec calls u ih.1
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    refine ⟨ ?_, asked_record ih.2 _ _ (by simp) ⟩
    rcases this with ⟨ at_, _ ⟩ | ⟨ rfl, e, rfl ⟩
    · exact idle at_
    · exact refused ih.1 _ _
  | @cancel calls u u' _ h ih =>
    have := cancel_spec u
    simp only [h, WP.spec_ok, WP.uncurry'_pair] at this
    refine ⟨ idle this.1, ?_ ⟩
    exact asked_record (T := Unit) (E := Unit) ih.2 (.Ok ()) (fun _ => .cancelled) (by simp)

end Proofs
