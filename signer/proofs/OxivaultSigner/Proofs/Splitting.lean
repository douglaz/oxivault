import OxivaultSigner.Proofs.Apart
import OxivaultSigner.Proofs.Joining

/-! # Splitting a file into parts -/

open Aeneas Aeneas.Std Result
open core_rs.splitting (Splitter)
open core_rs.joining (Joiner)

namespace Proofs.Codes

open Spec (base36)

/-! ## The numbers -/

/-- What `Splitter.new` computes: the parts are not larger than the room allows, and two digits count
them. -/
structure Fits (s : Splitter) (letters : Nat) : Prop where
  some : s.file.val ≠ []
  five : 5 ∣ s.size.val
  pos : 0 < s.size.val
  room : 8 + s.size.val / 5 * 8 ≤ letters
  total : s.total.val = (s.file.val.length + s.size.val - 1) / s.size.val
  few : s.total.val ≤ 1295

theorem splitter_new_spec (file : Slice U8) (letters : Usize) :
    Splitter.new file letters ⦃ r =>
      match r with
      | .Ok s => s.file = file ∧ Fits s letters.val ∧ letters.val ≤ 4296
      | .Err _ => True ⦄ := by
  have eight : core_rs.bbqr.HEADER.val = 8 := by simp [core_rs.bbqr.HEADER]
  have most_letters : core_rs.bbqr.MAX_LETTERS.val = 4296 := by simp [core_rs.bbqr.MAX_LETTERS]
  have most_parts : core_rs.bbqr.MAX_PARTS.val = 1295 := by simp [core_rs.bbqr.MAX_PARTS]
  unfold Splitter.new
  step as ⟨ b, hb ⟩
  split
  · simp
  rename_i some
  have some : 0 < file.val.length := List.length_pos_iff.mpr (by simpa [hb] using some)
  step as ⟨ i, h0 ⟩
  split
  · simp
  rename_i enough
  have enough : 16 ≤ letters.val := by scalar_tac
  split
  · simp
  rename_i short
  have short : letters.val ≤ 4296 := by scalar_tac
  step as ⟨ i1, h1 ⟩
  step as ⟨ i2, h2 ⟩
  step as ⟨ most, h3 ⟩
  step as ⟨ i4, h4 ⟩
  have pos : 0 < most.val := by omega
  step as ⟨ i5, h5 ⟩
  have small : i5.val ≤ i4.val := by rw [h5]; exact Nat.div_le_self ..
  have : i5.val + 1 ≤ Usize.max := by scalar_tac
  step as ⟨ fewest, h6 ⟩
  step as ⟨ i7, h7 ⟩
  step as ⟨ i8, h8 ⟩
  step as ⟨ i9, h9 ⟩
  step as ⟨ i10, h10 ⟩
  -- The size is not larger than the room.
  have fair : i8.val < most.val := by
    rw [h8, h6, h5]
    apply Nat.div_lt_of_lt_mul
    have h1 := Nat.div_add_mod i4.val most.val
    have h2 := Nat.mod_lt i4.val pos
    have : (i4.val / most.val + 1) * most.val = most.val * (i4.val / most.val) + most.val := by
      rw [Nat.succ_mul, Nat.mul_comm]
    omega
  have fits : i10.val + 5 ≤ most.val := by omega
  step as ⟨ size, h11 ⟩
  step as ⟨ i12, h12 ⟩
  have size_pos : 0 < size.val := by omega
  step as ⟨ i13, h13 ⟩
  have less : i13.val ≤ i12.val := by rw [h13]; exact Nat.div_le_self ..
  step as ⟨ total, h14 ⟩
  split
  · simp
  rename_i few
  have few : total.val ≤ 1295 := by scalar_tac
  simp only [WP.spec_ok]
  refine ⟨ trivial, ?_, short ⟩
  constructor
  · exact List.length_pos_iff.mp some
  · exact ⟨ i9.val + 1, by simp only; omega ⟩
  · exact size_pos
  · simp only; omega
  · have : file.val.length + size.val - 1 = i12.val + size.val := by scalar_tac
    simp only [this, Nat.add_div_right _ size_pos, h14, h13]
  · exact few

/-! ## One part -/

/-- The piece at position `i`. -/
def blockAt (s : Splitter) (i : Nat) : List UInt8 :=
  ((Meaning.bytes s.file.val).drop (s.size.val * i)).take s.size.val

theorem blocks_eq {s : Splitter} {letters : Nat} (f : Fits s letters) :
    Spec.cut s.size.val (Meaning.bytes s.file.val) = (List.range s.total.val).map (blockAt s) := by
  rw [Spec.cut, bytes_length, ← f.total]; rfl

theorem data_spec {s : Splitter} {letters : Nat} (f : Fits s letters) (index : Usize)
    (lt : index.val < s.total.val) :
    Splitter.data s index ⦃ d => Meaning.bytes d.val = blockAt s index.val ∧
      0 < d.val.length ∧ d.val.length ≤ s.size.val ⦄ := by
  have pos := f.pos
  have some := List.length_pos_iff.mpr f.some
  -- Where the parts begin and end.
  have ends := Nat.div_add_mod (s.file.val.length + s.size.val - 1) s.size.val
  have rest := Nat.mod_lt (s.file.val.length + s.size.val - 1) pos
  rw [← f.total] at ends
  have starts : (index.val + 1) * s.size.val ≤ s.total.val * s.size.val := Nat.mul_le_mul_right _ lt
  rw [Nat.succ_mul] at starts
  rw [Nat.mul_comm] at ends
  have start_lt : index.val * s.size.val < s.file.val.length := by omega
  unfold Splitter.data
  step as ⟨ start, h1 ⟩
  step as ⟨ i, h2 ⟩
  split
  · rename_i last
    have last : index.val + 1 = s.total.val := by rw [← h2, last]
    rw [← last, Nat.succ_mul] at ends
    step as ⟨ d, h3, h4 ⟩
    have len : d.val.length = s.file.val.length - start.val := by rw [h3, List.length_drop]
    refine ⟨ ?_, by omega, by omega ⟩
    rw [blockAt, List.take_of_length_le (by rw [List.length_drop, bytes_length, Nat.mul_comm]; omega),
      h3, h1, Nat.mul_comm]
    simp [Meaning.bytes, List.map_drop]
  · rename_i not_last
    have not_last : index.val + 1 < s.total.val := by
      have : i.val ≠ s.total.val := fun h => not_last (UScalar.eq_of_val_eq h)
      omega
    have more : (index.val + 1 + 1) * s.size.val ≤ s.total.val * s.size.val :=
      Nat.mul_le_mul_right _ not_last
    rw [Nat.succ_mul, Nat.succ_mul] at more
    have : start.val + s.size.val ≤ s.file.val.length := by omega
    step as ⟨ i1, h3 ⟩
    have inside : i1.val ≤ s.file.val.length := by omega
    have order : start.val ≤ i1.val := by omega
    step as ⟨ d, h4, h5 ⟩
    have same : Meaning.bytes d.val = blockAt s index.val := by
      rw [blockAt, h4, h3, h1, Nat.mul_comm index.val]
      simp [Meaning.bytes, List.slice, List.map_drop, List.map_take]
    have len := congrArg List.length same
    rw [blockAt, bytes_length, List.length_take, List.length_drop, bytes_length, Nat.mul_comm] at len
    exact ⟨ same, by omega, by omega ⟩

/-! ## The text of a part -/

theorem base_36_is (d : Usize) (h : d.val < 36) :
    Array.index_usize core_rs.splitting.BASE_36 d ⦃ c => Meaning.byte c = alphabet36[d.val]! ⦄ := by
  have e : Meaning.bytes core_rs.splitting.BASE_36.val = alphabet36 := by
    simp only [core_rs.splitting.BASE_36, Array.make]; rfl
  step as ⟨ c, hc ⟩
  rw [← e, getElem!_pos _ _ (by rw [bytes_length]; simpa using h)]
  simp [Meaning.bytes, hc]

theorem base_32_is (d : Usize) (h : d.val < 32) :
    Array.index_usize core_rs.splitting.BASE_32 d ⦃ c =>
      Meaning.byte c = Spec.base32Alphabet[d.val]! ⦄ := by
  have e : Meaning.bytes core_rs.splitting.BASE_32.val = Spec.base32Alphabet := by
    simp only [core_rs.splitting.BASE_32, Array.make]; rfl
  step as ⟨ c, hc ⟩
  rw [← e, getElem!_pos _ _ (by rw [bytes_length]; simpa using h)]
  simp [Meaning.bytes, hc]

theorem write_header_spec (total index : Usize) (out : Slice U8) (room : 8 ≤ out.val.length) (few : total.val ≤ 1295) (lt : index.val < total.val) :
    core_rs.splitting.write_header total index out ⦃ out' =>
      out'.val.length = out.val.length ∧
      (Meaning.bytes out'.val).take 8 = Spec.ascii "B$" ++ Spec.Encoding.base32.letter ++
        Spec.psbtType ++ base36 total.val ++ base36 index.val ⦄ := by
  unfold core_rs.splitting.write_header
  step as ⟨ o1, h1 ⟩
  step as ⟨ o2, h2 ⟩
  step as ⟨ o3, h3 ⟩
  have l3 : o3.val.length = out.val.length := by simp [h3, h2, h1]
  step as ⟨ o4, h4 ⟩
  have l4 : o4.val.length = out.val.length := by simp [h4, l3]
  step as ⟨ i1, e1 ⟩
  step with base_36_is i1 (by omega) as ⟨ c4, hc4 ⟩
  step as ⟨ o5, h5 ⟩
  have l5 : o5.val.length = out.val.length := by simp [h5, l4]
  step as ⟨ i3, e3 ⟩
  step with base_36_is i3 (by omega) as ⟨ c5, hc5 ⟩
  step as ⟨ o6, h6 ⟩
  have l6 : o6.val.length = out.val.length := by simp [h6, l5]
  step as ⟨ i5, e5 ⟩
  step with base_36_is i5 (by omega) as ⟨ c6, hc6 ⟩
  step as ⟨ o7, h7 ⟩
  have l7 : o7.val.length = out.val.length := by simp [h7, l6]
  step as ⟨ i7, e7 ⟩
  step with base_36_is i7 (by omega) as ⟨ c7, hc7 ⟩
  step as ⟨ o8, h8 ⟩
  refine ⟨ by simp [h8, l7], ?_ ⟩
  obtain ⟨ x0, x1, x2, x3, x4, x5, x6, x7, rest, e ⟩ : ∃ x0 x1 x2 x3 x4 x5 x6 x7 rest,
      out.val = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest := by
    generalize out.val = l at room
    match l, room with
    | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest, _ =>
      exact ⟨ x0, x1, x2, x3, x4, x5, x6, x7, rest, rfl ⟩
  have now : o8.val = 66#u8 :: 36#u8 :: 50#u8 :: 80#u8 :: c4 :: c5 :: c6 :: c7 :: rest := by
    simp [h8, h7, h6, h5, h4, h3, h2, h1, e]
  have d1 : base36 total.val = [Meaning.byte c4, Meaning.byte c5] := by rw [hc4, hc5, e1, e3]; rfl
  have d2 : base36 index.val = [Meaning.byte c6, Meaning.byte c7] := by rw [hc6, hc7, e5, e7]; rfl
  rw [now, d1, d2]
  rfl

theorem write_data_loop_spec (iter : core.ops.range.Range Usize) (data out : Slice U8)
    (small : data.val.length ≤ 4000) (start : 8 ≤ iter.start.val)
    (hend : iter.end.val = 8 + (data.val.length * 8 + 4) / 5) (room : iter.end.val ≤ out.val.length)
    (le : iter.start.val ≤ iter.end.val)
    (text : List UInt8) (len : text.length = 8)
    (so_far : (Meaning.bytes out.val).take iter.start.val =
      text ++ (Spec.base32 (Meaning.bytes data.val)).take (iter.start.val - 8)) :
    core_rs.splitting.write_data_loop iter data out ⦃ out' => out'.val.length = out.val.length ∧
      (Meaning.bytes out'.val).take iter.end.val = text ++ Spec.base32 (Meaning.bytes data.val) ⦄ := by
  unfold core_rs.splitting.write_data_loop
  have eight : core_rs.bbqr.HEADER.val = 8 := by simp [core_rs.bbqr.HEADER]
  have length : (Spec.base32 (Meaning.bytes data.val)).length = (data.val.length * 8 + 4) / 5 := by
    rw [Spec.base32, List.length_map, groups_length, bytes_length]
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ i1, h1 ⟩
    have inside : i1.val < (data.val.length * 8 + 4) / 5 := by omega
    step as ⟨ v, h2, h3 ⟩
    simp only [lift, Std.bind_ok]
    step with base_32_is (UScalar.cast UScalarTy.Usize v) (by scalar_tac) as ⟨ c, h4 ⟩
    have cast : (UScalar.cast UScalarTy.Usize v).val = v.val := by scalar_tac
    step as ⟨ out1, h5 ⟩
    have l1 : out1.val.length = out.val.length := by simp [h5]
    have k_lt : iter.start.val - 8 < (Spec.base32 (Meaning.bytes data.val)).length := by omega
    have letter : Meaning.byte c = (Spec.base32 (Meaning.bytes data.val))[iter.start.val - 8] := by
      rw [h4, cast, h2, h1, eight]
      simp only [Spec.base32, List.getElem_map]
      rw [getElem!_pos (Spec.fiveBitGroups _) _ (by rw [groups_length, bytes_length]; omega)]
    apply WP.spec_mono (write_data_loop_spec iter' data out1 small (by omega) (by rw [he]; exact hend)
      (by rw [he, l1]; exact room) (by rw [he]; omega) text len ?_)
    · rw [he, l1]; exact fun _ h => h
    · rw [hs, show iter.start.val + 1 - 8 = iter.start.val - 8 + 1 by omega, take_succ_byte k_lt,
        ← List.append_assoc, ← so_far, h5, Slice.set_val_eq]
      simp only [Meaning.bytes, ← List.map_take]
      rw [take_set_succ _ _ _ (by omega), List.map_append]
      simp only [List.map_cons, List.map_nil]
      rw [letter]; rfl
  · have : iter.start.val = iter.end.val := by omega
    simp only [WP.spec_ok]
    refine ⟨ trivial, ?_ ⟩
    rw [← this, so_far, List.take_of_length_le (by omega)]
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem part_spec {s : Splitter} {letters : Nat} (f : Fits s letters) (most : letters ≤ 4296)
    (index : Usize) (out : Slice U8) :
    Splitter.part s index out ⦃ (r : core.result.Result Usize core_rs.refusal.Refusal × Slice U8) =>
      match r.1 with
      | .Ok length => index.val < s.total.val ∧ length.val ≤ letters ∧ length.val ≤ r.2.val.length ∧
          (Meaning.bytes r.2.val).take length.val = Spec.bbqrPart .base32
            Spec.psbtType s.total.val index.val (blockAt s index.val)
      | .Err _ => s.total.val ≤ index.val ∨ out.val.length < letters ⦄ := by
  have eight : core_rs.bbqr.HEADER.val = 8 := by simp [core_rs.bbqr.HEADER]
  unfold Splitter.part
  split
  · simp only [WP.spec_ok]; exact .inl (by scalar_tac)
  rename_i lt
  have lt : index.val < s.total.val := by scalar_tac
  step with data_spec f index lt as ⟨ data, h1, h2, h3 ⟩
  have room := f.room
  obtain ⟨ m, five ⟩ := f.five
  have small : data.val.length ≤ 2680 := by omega
  step as ⟨ i1, h4 ⟩
  step as ⟨ i2, h5 ⟩
  step as ⟨ i3, h6 ⟩
  step as ⟨ length, h7 ⟩
  have length_le : length.val ≤ letters := by scalar_tac
  split
  · simp only [WP.spec_ok]; exact .inr (by scalar_tac)
  rename_i enough
  have enough : length.val ≤ out.val.length := by scalar_tac
  step with write_header_spec s.total index out (by omega) f.few lt as ⟨ o1, l1, h8 ⟩
  have eight_letters := congrArg List.length h8
  rw [List.length_take, bytes_length, Nat.min_eq_left (by omega)] at eight_letters
  step with write_data_loop_spec { start := core_rs.bbqr.HEADER, «end» := length } data o1
    (by omega) (by simp only [eight]; omega) (by simp only; scalar_tac) (by simp only; omega)
    (by simp only; omega) _ eight_letters.symm
    (by simp only [eight]; simpa using h8) as ⟨ o2, l2, h9 ⟩
  refine ⟨ lt, length_le, by omega, ?_ ⟩
  rw [h9, h1]; rfl

/-! ## The series -/

/-- The file, cut into its parts. -/
def cutFile (s : Splitter) : List (List UInt8) := Spec.cut s.size.val (Meaning.bytes s.file.val)

theorem cutFile_length {s : Splitter} {letters : Nat} (f : Fits s letters) :
    (cutFile s).length = s.total.val := by rw [cutFile, blocks_eq f]; simp

theorem cutFile_get {s : Splitter} {letters : Nat} (f : Fits s letters) {i : Nat} {d : List UInt8} :
    (cutFile s)[i]? = some d ↔ i < s.total.val ∧ blockAt s i = d := by
  rw [cutFile, blocks_eq f, List.getElem?_map]
  by_cases lt : i < s.total.val
  · rw [List.getElem?_range lt]; simp [lt]
  · rw [List.getElem?_eq_none (by simpa using lt)]; simp [lt]

theorem block_length {s : Splitter} {letters : Nat} (f : Fits s letters) (i : Nat)
    (lt : i < s.total.val) : 0 < (blockAt s i).length ∧ (blockAt s i).length ≤ s.size.val ∧
      (i + 1 < s.total.val → (blockAt s i).length = s.size.val) := by
  have few := f.few
  obtain ⟨ d, -, same, h1, h2 ⟩ :=
    comes_back (data_spec f (UScalar.ofNatCore i (by scalar_tac)) (by simpa using lt))
  have same : Meaning.bytes d.val = blockAt s i := by simpa using same
  rw [← same, bytes_length]
  refine ⟨ h1, h2, fun more => ?_ ⟩
  have len := congrArg List.length same
  rw [blockAt, bytes_length, List.length_take, List.length_drop, bytes_length] at len
  have ends := Nat.div_add_mod (s.file.val.length + s.size.val - 1) s.size.val
  have rest := Nat.mod_lt (s.file.val.length + s.size.val - 1) f.pos
  rw [← f.total] at ends
  have : s.size.val * (i + 1 + 1) ≤ s.size.val * s.total.val := Nat.mul_le_mul_left _ more
  rw [Nat.mul_succ, Nat.mul_succ] at this
  omega

theorem cutFile_blocks {s : Splitter} {letters : Nat} (f : Fits s letters) : Spec.Blocks (cutFile s) := by
  have len := cutFile_length f
  have some : 0 < s.total.val := by
    have h1 := List.length_pos_iff.mpr f.some
    have h2 := f.pos
    rw [f.total]
    exact Nat.div_pos (by omega) h2
  constructor
  · intro none; rw [none] at len; simp at len; omega
  · rw [len]; exact f.few
  · intro b mem
    obtain ⟨ i, hi ⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨ lt, rfl ⟩ := (cutFile_get f).mp hi
    exact List.length_pos_iff.mp (block_length f i lt).1
  · intro i j a b ha hb hi hj
    rw [len] at hi hj
    obtain ⟨ lt, rfl ⟩ := (cutFile_get f).mp ha
    obtain ⟨ lt', rfl ⟩ := (cutFile_get f).mp hb
    rw [(block_length f i lt).2.2 hi, (block_length f j lt').2.2 hj]
  · intro i j a b ha hb hi hj
    rw [len] at hi hj
    obtain ⟨ lt, rfl ⟩ := (cutFile_get f).mp ha
    obtain ⟨ lt', rfl ⟩ := (cutFile_get f).mp hb
    rw [(block_length f i lt).2.2 hi]; exact (block_length f j lt').2.1

/-! ## What a joiner has been given -/

/-- The joiner holds these parts, all of one series, and nothing else came in. -/
structure Given (j : Joiner) (texts : List (List UInt8)) (parts : Parts) : Prop where
  keeps : Keeps j parts
  of_text : ∀ t ∈ texts, ∃ i d, parts i = some d ∧
    t = Spec.bbqrPart (e j.encoding) Spec.psbtType j.total.val i d
  of_part : ∀ i d, parts i = some d →
    Spec.bbqrPart (e j.encoding) Spec.psbtType j.total.val i d ∈ texts

theorem given_none {j : Joiner} (h : Keeps j fun _ => none) : Given j [] fun _ => none :=
  ⟨ h, by simp, by simp ⟩

theorem given_add {j j' : Joiner} {texts : List (List UInt8)} {parts : Parts} (g : Given j texts parts)
    {text : Slice U8} (added : Joiner.add j text = ok (.Ok (), j')) :
    ∃ parts', Given j' (Meaning.bytes text.val :: texts) parts' := by
  obtain ⟨ r, e1, h ⟩ := comes_back (add_spec g.keeps text)
  obtain rfl : r = (.Ok (), j') := Result.ok_injective (e1.symm.trans added)
  obtain ⟨ i, d, suits, old, text_is, keeps ⟩ := h
  simp only at suits text_is keeps
  -- The joiner had nothing, or it had parts of the same series.
  have same {i' d'} (h : parts i' = some d') :
      j.total.val = j'.total.val ∧ e j.encoding = e j'.encoding :=
    suits.same_file (by have := g.keeps.within i' d' h; omega)
  refine ⟨ _, keeps, ?_, ?_ ⟩
  · intro t mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨ i, d, Function.update_self .., text_is ⟩
    · obtain ⟨ i', d', here, is ⟩ := g.of_text t mem
      refine ⟨ i', d', ?_, by rw [← (same here).1, ← (same here).2]; exact is ⟩
      by_cases h : i' = i
      · subst h
        rw [Function.update_self]
        rcases old with none | here'
        · simp [none] at here
        · exact here'.symm.trans here
      · rw [Function.update_of_ne h]; exact here
  · intro i' d' h
    by_cases h' : i' = i
    · subst h'
      rw [Function.update_self] at h
      obtain rfl := Option.some.inj h
      rw [← text_is]; exact List.mem_cons_self
    · rw [Function.update_of_ne h'] at h
      rw [← (same h).1, ← (same h).2]
      exact List.mem_cons_of_mem _ (g.of_part i' d' h)

theorem given_refused {j j' : Joiner} {texts : List (List UInt8)} {parts : Parts}
    (g : Given j texts parts) {text : Slice U8} {why : core_rs.refusal.Refusal}
    (refused : Joiner.add j text = ok (.Err why, j')) : j' = j := by
  obtain ⟨ r, e1, h ⟩ := comes_back (add_spec g.keeps text)
  obtain rfl : r = (.Err why, j') := Result.ok_injective (e1.symm.trans refused)
  exact h.1

/-! ## Reading what the writer made -/

theorem mem_series {en : Spec.Encoding} {type : List UInt8} {blocks : List (List UInt8)} {t : List UInt8} :
    t ∈ Spec.series en type blocks ↔
      ∃ i d, blocks[i]? = some d ∧ t = Spec.bbqrPart en type blocks.length i d := by
  simp only [Spec.series, List.mem_iff_getElem?, List.getElem?_mapIdx, Option.map_eq_some_iff]
  constructor
  · rintro ⟨ i, d, h, rfl ⟩; exact ⟨ i, d, h, rfl ⟩
  · rintro ⟨ i, d, h, rfl ⟩; exact ⟨ i, d, h, rfl ⟩

/-- The series of a file, as the writer makes it. -/
def written (s : Splitter) : List (List UInt8) := Spec.series .base32 Spec.psbtType (cutFile s)

variable {s : Splitter} {letters : Nat} {j : Joiner} {texts : List (List UInt8)} {parts : Parts}

/-- If all texts are from this series, so are the parts. -/
theorem parts_of_series (f : Fits s letters) (g : Given j texts parts)
    (all : ∀ t ∈ texts, t ∈ written s) {i : Nat} {d : List UInt8} (h : parts i = some d) :
    j.total.val = s.total.val ∧ e j.encoding = .base32 ∧ blockAt s i = d := by
  obtain ⟨ i', d', at', same ⟩ := mem_series.mp (all _ (g.of_part i d h))
  obtain ⟨ lt, rfl ⟩ := (cutFile_get f).mp at'
  rw [cutFile_length f, part_text, part_text] at same
  obtain ⟨ h1, h2 ⟩ := List.append_inj same (by rw [header_length, header_length])
  obtain ⟨ h3, h4, rfl ⟩ := header_injective g.keeps.few f.few (g.keeps.within i d h) lt h1
  rw [h3] at h2
  exact ⟨ h4, h3, (write_injective _ h2).symm ⟩

theorem series_accepted (f : Fits s letters) (most : letters ≤ 4296)
    (room : s.total.val * s.size.val ≤ 262144) (g : Given j texts parts)
    (all : ∀ t ∈ texts, t ∈ written s) (text : Slice U8) (mem : Meaning.bytes text.val ∈ written s) :
    Joiner.add j text ⦃ (r : core.result.Result Unit core_rs.refusal.Refusal × Joiner) =>
      r.1 = .Ok () ⦄ := by
  apply WP.spec_mono (add_spec g.keeps text)
  rintro ⟨ r, j' ⟩ h
  rcases r with ⟨ ⟩ | why
  · rfl
  exfalso
  obtain ⟨ -, h ⟩ := h
  obtain ⟨ i, d, at', text_is ⟩ := mem_series.mp mem
  obtain ⟨ lt, rfl ⟩ := (cutFile_get f).mp at'
  rw [cutFile_length f] at text_is
  have from_series {i d} (h : parts i = some d) := parts_of_series f g all h
  obtain ⟨ some_bytes, le_size, inner ⟩ := block_length f i lt
  have pos : 0 < s.total.val := by omega
  refine h .base32 s.total.val i (blockAt s i) ?_ ?_ ?_ text_is
  · refine ⟨ f.few, lt, List.length_pos_iff.mp some_bytes, fun some => ?_, fun lt' => ⟨ ?_, ?_, ?_ ⟩,
      fun last => ⟨ ?_, ?_ ⟩ ⟩
    · obtain ⟨ i', d', h' ⟩ := g.keeps.begun some
      exact ⟨ (from_series h').1, (from_series h').2.1 ⟩
    · intro some
      obtain ⟨ i', d', lt', h' ⟩ := g.keeps.no_inner some
      obtain ⟨ t, -, rfl ⟩ := from_series h'
      rw [← g.keeps.inner i' _ h' lt', inner (by assumption), (block_length f i' (by omega)).2.2 (by omega)]
    · by_cases none : j.last.val = 0
      · omega
      obtain ⟨ i', d', last, h' ⟩ := g.keeps.no_runt none
      obtain ⟨ t, -, rfl ⟩ := from_series h'
      rw [← g.keeps.runt i' _ h' last, inner lt']
      exact (block_length f i' (by omega)).2.1
    · rw [inner lt', Nat.le_div_iff_mul_le pos, Nat.mul_comm]; exact room
    · intro some
      obtain ⟨ i', d', last', h' ⟩ := g.keeps.no_runt some
      obtain ⟨ t, -, rfl ⟩ := from_series h'
      rw [← g.keeps.runt i' _ h' last', show i' = i by omega]
    · intro some
      obtain ⟨ i', d', lt', h' ⟩ := g.keeps.no_inner some
      obtain ⟨ t, -, rfl ⟩ := from_series h'
      rw [← g.keeps.inner i' _ h' lt', (block_length f i' (by omega)).2.2 (by omega)]
      exact le_size
  · cases h' : parts i with
    | none => exact .inl rfl
    | some d => exact .inr (by rw [(from_series h').2.2])
  · have room := f.room
    obtain ⟨ m, five ⟩ := f.five
    have len := congrArg List.length text_is
    rw [bytes_length, part_text, List.length_append, header_length, write_eq, List.length_map,
      values_length] at len
    simp only [width] at len
    omega

theorem series_joined (f : Fits s letters) (g : Given j texts parts) (all : ∀ t ∈ texts, t ∈ written s)
    (each : ∀ t ∈ written s, t ∈ texts) :
    Joiner.joined j ⦃ r => ∃ file, r = some file ∧ Meaning.bytes file.val = Meaning.bytes s.file.val ⦄ := by
  have from_series {i d} (h : parts i = some d) := parts_of_series f g all h
  have there (i : Nat) (lt : i < s.total.val) : parts i = some (blockAt s i) := by
    have mem : _ ∈ written s := mem_series.mpr ⟨ i, blockAt s i, (cutFile_get f).mpr ⟨ lt, rfl ⟩, rfl ⟩
    obtain ⟨ i', d', h, same ⟩ := g.of_text _ (each _ mem)
    obtain ⟨ h1, h2, rfl ⟩ := from_series h
    rw [cutFile_length f, part_text, part_text] at same
    obtain ⟨ h3, - ⟩ := List.append_inj same (by rw [header_length, header_length])
    obtain ⟨ -, -, rfl ⟩ := header_injective f.few g.keeps.few lt (by have := g.keeps.within i' _ h; omega) h3
    exact h
  have pos : 0 < s.total.val := by
    have := List.length_pos_iff.mpr (cutFile_blocks f).some_block
    rwa [cutFile_length f] at this
  have total := (from_series (there 0 pos)).1
  apply WP.spec_mono (joined_spec g.keeps)
  rintro (_ | file) h
  · rcases h with zero | ⟨ i, lt, none ⟩
    · omega
    · rw [there i (by omega)] at none; simp at none
  · refine ⟨ file, rfl, ?_ ⟩
    rw [h.2.2, total, ← Proofs.Pages.cut_flatten s.size.val f.pos (Meaning.bytes s.file.val), blocks_eq f]
    congr 1
    apply List.map_congr_left
    intro i mem
    rw [there i (by simpa using mem)]; rfl

end Proofs.Codes
