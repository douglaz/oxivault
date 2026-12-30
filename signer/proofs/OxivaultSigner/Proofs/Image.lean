import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Proofs.Unwrapping

/-! # The image, as the updater reads it -/

open Aeneas Aeneas.Std Result
open Spec Spec.Firmware
open core_rs.image (Reading Image Verifier)
open core.result.Result (Ok Err)
open Meaning (bytes byte)

open Proofs.Derive (copy_whole)

namespace Proofs

theorem header_at : core_rs.image.HEADER_AT.val = 0x3F80 := by unfold core_rs.image.HEADER_AT; rfl
theorem signature_at : core_rs.image.SIGNATURE_AT.val = 0x3FC0 := by
  unfold core_rs.image.SIGNATURE_AT; rfl
theorem code_at : core_rs.image.CODE_AT.val = 0x4000 := by unfold core_rs.image.CODE_AT; rfl

@[step]
theorem add_hashing (h : core_rs.hash.Hasher core_rs.sha256.Sha256 64#usize) (b : U8)
    (message : List UInt8) (before : Hashing h message) :
    core_rs.hash.Hasher.add shaCompress h b ⦃ h' => Hashing h' (message ++ [byte b]) ⦄ := by
  unfold core_rs.hash.Hasher.add
  step with push_byte_spec follows_sha256 h b message before.1 as ⟨ h1, h_h1, h_len ⟩
  step as ⟨ n, hn ⟩
  refine ⟨ h_h1, ?_ ⟩
  simp only [List.length_append, List.length_singleton]
  have := before.2
  have one : (1#u128 : U128).val = 1 := rfl
  have size : UScalar.size .U128 = 2 ^ 128 := by simp [UScalar.size, U128.size, U128.numBits]
  rw [hn, core.num.U128.wrapping_add_val_eq, one, h_len, this, size, Nat.mod_add_mod]

/-- What a reading knows about the image that it has read so far. -/
structure Read (r : Reading) (image : List UInt8) : Prop where
  length : r.length.val = image.length
  header : ∀ i < 128, 0x3F80 + i < image.length → (bytes r.header.val)[i]? = image[0x3F80 + i]?
  signed : Hashing r.signed (signed image)

@[step]
theorem new_reading_spec : Reading.new ⦃ r => Read r [] ⦄ := by
  unfold Reading.new
  step as ⟨ c, hc ⟩
  step as ⟨ h, hh ⟩
  exact ⟨ rfl, by simp, hh ⟩

theorem signed_before {image : List UInt8} (b : UInt8) (h : image.length < 0x3FC0) :
    signed (image ++ [b]) = signed image ++ [b] := by
  rw [signed, signed, List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega),
    List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]
  simp

theorem signed_within {image : List UInt8} (b : UInt8) (h : 0x3FC0 ≤ image.length)
    (h' : image.length < 0x4000) : signed (image ++ [b]) = signed image := by
  rw [signed, signed, List.take_append_of_le_length h,
    List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]

theorem signed_after {image : List UInt8} (b : UInt8) (h : 0x4000 ≤ image.length) :
    signed (image ++ [b]) = signed image ++ [b] := by
  rw [signed, signed, List.take_append_of_le_length (by omega), List.drop_append_of_le_length h,
    List.append_assoc]

@[step]
theorem reading_add_spec (r : Reading) (b : U8) (image : List UInt8) (h : Read r image)
    (room : image.length < 2 ^ 32 - 1) : Reading.add r b ⦃ r' => Read r' (image ++ [byte b]) ⦄ := by
  have len := h.length
  have ha := header_at
  have hs := signature_at
  have hc := code_at
  unfold Reading.add
  step as ⟨ at_, h_at ⟩
  have h_at : at_.val = image.length := by rw [h_at, ← len]; exact U32.cast_Usize_val_eq _
  have hdr := h.header
  have more (l : List UInt8) : (l ++ [byte b]).length = l.length + 1 := by simp
  split
  · rename_i early
    have early : image.length < 0x3F80 := by scalar_tac
    step with add_hashing r.signed b _ h.signed as ⟨ h1, h_h1 ⟩
    step as ⟨ n, hn ⟩
    refine ⟨ by rw [hn, len, more], fun i lt lt' => ?_, by rw [signed_before _ (by omega)]; exact h_h1 ⟩
    rw [more] at lt'; omega
  · split
    · rename_i late
      have late : 0x4000 ≤ image.length := by scalar_tac
      step with add_hashing r.signed b _ h.signed as ⟨ h1, h_h1 ⟩
      step as ⟨ n, hn ⟩
      refine ⟨ by rw [hn, len, more], fun i lt lt' => ?_, by rw [signed_after _ late]; exact h_h1 ⟩
      rw [hdr i lt (by omega), List.getElem?_append_left (by omega)]
    · rename_i a c
      have a : 0x3F80 ≤ image.length := by scalar_tac
      have c : image.length < 0x4000 := by scalar_tac
      step as ⟨ i, hi ⟩
      step as ⟨ a1, h_a1 ⟩
      have new_header : ∀ i < 128, 0x3F80 + i < (image ++ [byte b]).length →
          (bytes a1.val)[i]? = (image ++ [byte b])[0x3F80 + i]? := by
        rw [h_a1, Array.set_val_eq]
        exact filled (k := i.val) b (by simp) (by omega) (by omega) hdr
      split
      · rename_i before
        have before : image.length < 0x3FC0 := by scalar_tac
        step with add_hashing r.signed b _ h.signed as ⟨ h1, h_h1 ⟩
        step as ⟨ n, hn ⟩
        exact ⟨ by rw [hn, len, more], new_header, by rw [signed_before _ before]; exact h_h1 ⟩
      · rename_i within
        have within : 0x3FC0 ≤ image.length := by scalar_tac
        step as ⟨ n, hn ⟩
        exact ⟨ by rw [hn, len, more], new_header, by rw [signed_within _ within c]; exact h.signed ⟩

/-! ## What the header says -/

/-- The whole header is there. -/
theorem header_part {r : Reading} {image : List UInt8} (h : Read r image) (i k : Nat)
    (inside : i + k ≤ 128) (whole : 0x4000 ≤ image.length) :
    part (bytes r.header.val) i k = part image (0x3F80 + i) k :=
  part_of h.header inside (by omega)

@[step]
theorem reading_number_spec (r : Reading) (i : Usize) (lt : i.val + 3 < 128) :
    Reading.number r i ⦃ n => n.val = number (bytes r.header.val) i.val ⦄ :=
  four_spec r.header i lt

@[step]
theorem eight_spec (r : Reading) (i : Usize) (lt : i.val + 8 ≤ 128) :
    Reading.eight r i ⦃ a => bytes a.val = part (bytes r.header.val) i.val 8 ⦄ := by
  unfold Reading.eight
  step as ⟨ a, back, ha, hb ⟩
  step as ⟨ e, he ⟩
  step as ⟨ s, hs ⟩
  have ls : s.val.length = 8 := by simp [hs, List.slice]; omega
  rw [copy_whole _ _ _ (by simp [ha, ls])]
  simp only [Std.bind_ok, WP.spec_ok, hb]
  rw [Array.from_slice_val _ _ (by simp [ls]), hs, bytes_slice, Array.val_to_slice, he,
    Nat.add_sub_cancel_left]

theorem same_as_spec (a b : Reading) (x y : List UInt8) (ha : Read a x) (hb : Read b y) :
    Reading.same_as a b ⦃ r => r = true ↔ x.length = y.length ∧
      bytes a.header.val = bytes b.header.val ∧ digest x = digest y ⦄ := by
  have same : a.length = b.length ↔ x.length = y.length := by
    rw [← ha.length, ← hb.length]; exact UScalar.eq_equiv _ _
  unfold Reading.same_as
  split
  · rename_i e
    step as ⟨ s, hs ⟩
    step as ⟨ t, ht ⟩
    step as ⟨ r, hr ⟩
    rw [hs, ht, Array.val_to_slice, Array.val_to_slice] at hr
    split
    · rename_i yes
      step with finish_twice_spec _ _ ha.signed as ⟨ d, hd ⟩
      step as ⟨ s2, hs2 ⟩
      step with finish_twice_spec _ _ hb.signed as ⟨ d', hd' ⟩
      step as ⟨ s3, hs3 ⟩
      step as ⟨ r2, hr2 ⟩
      rw [hr2, hs2, hs3, Array.val_to_slice, Array.val_to_slice, hd, hd']
      exact ⟨ fun e' => ⟨ same.mp e, hr.mp yes, e' ⟩, fun e' => e'.2.2 ⟩
    · rename_i no
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
      exact fun _ e' => absurd (hr.mpr e') no
  · rename_i ne
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    exact fun e => absurd (same.mpr e) ne

theorem bit_of (n : Nat) (i : Nat) : n &&& 2 ^ i = 0 ↔ n.testBit i = false := by
  rw [Nat.and_two_pow]
  cases n.testBit i <;> simp

theorem bit_is {n f mask : U32} {i : Nat} (hm : mask.val = 2 ^ i) (hf : f.val = (n &&& mask).val) :
    (f != 0#u32) = true ↔ n.val.testBit i = true := by
  have e : f.val = 0 ↔ n.val.testBit i = false := by rw [hf, UScalar.val_and, hm, bit_of]
  rw [← Bool.not_eq_false (n.val.testBit i), ← e]
  simp

theorem keys_known : (Array.to_slice core_rs.image.KEYS).len.val = 6 := by
  rw [Slice.len_val, Slice.length, Array.val_to_slice]; exact core_rs.image.KEYS.property

theorem ne_false {n : UScalarTy} {a b : UScalar n} (h : ¬ (a != b) = true) : a = b :=
  UScalar.eq_of_val_eq (by simpa using h)

@[step]
theorem hardware_bit_spec (model : core_rs.image.Model) :
    core_rs.image.Model.hardware_bit model ⦃ bit => bit.val = 2 ^ (Meaning.Updater.device model).compatibilityBit ⦄ := by
  cases model <;> simp [core_rs.image.Model.hardware_bit, Meaning.Updater.device,
    Model.compatibilityBit, WP.spec_ok] <;> decide

theorem image_spec (r : Reading) (model : core_rs.image.Model) (image : List UInt8) (h : Read r image) :
    Reading.image r model ⦃ o => ∀ i, o = .Ok i → ForThisDevice (Meaning.Updater.device model) image ∧
      i.key.val = key image ∧ key image < 6 ∧ i.length.val = image.length ∧
      bytes i.version.val = part image (0x3F80 + 12) 8 ∧
      bytes i.date.val = part image (0x3F80 + 4) 8 ∧
      (i.forbids_older = true ↔ ForbidsOlder image) ∧ ¬ (key image = 0 ∧ ForbidsOlder image) ⦄ := by
  have at0 : (0#usize : Usize).val = 0 := rfl
  have c_step : core_rs.image.LENGTH_STEP.val = 512 := by unfold core_rs.image.LENGTH_STEP; rfl
  have c_short : core_rs.image.SHORTEST.val = 0x40000 := by unfold core_rs.image.SHORTEST; rfl
  have c_long : core_rs.image.LONGEST.val = 0x1E0000 := by unfold core_rs.image.LONGEST; rfl
  have c_magic : core_rs.image.MAGIC.val = 0xCC001234 := by unfold core_rs.image.MAGIC; rfl
  have c_high : core_rs.image.HIGH_WATER.val = 2 ^ 0 := by unfold core_rs.image.HIGH_WATER; rfl
  have len := h.length
  unfold Reading.image
  step as ⟨ n0, h0 ⟩
  split
  · simp
  rename_i e0
  split
  · simp
  rename_i short
  split
  · simp
  rename_i long
  have short : 0x40000 ≤ image.length := by rw [← len, ← c_short]; scalar_tac
  have long : image.length ≤ 0x1E0000 := by rw [← len, ← c_long]; scalar_tac
  have hd (i : Nat) (le : i + 4 ≤ 128) :
      number (bytes r.header.val) i = number image (0x3F80 + i) := by
    rw [number, number, header_part h i 4 le (by omega)]
  step as ⟨ m, hm ⟩
  split
  · simp
  rename_i em
  step as ⟨ n24, h24 ⟩
  split
  · simp
  rename_i e24
  step as ⟨ n32, h32 ⟩
  step as ⟨ bit, hbit ⟩
  step as ⟨ a, ha, ha' ⟩
  split
  · simp
  rename_i e32
  step as ⟨ k, hk ⟩
  step as ⟨ k', hk' ⟩
  step as ⟨ s, hs ⟩
  split
  · simp
  rename_i known
  step as ⟨ n28, h28 ⟩
  step as ⟨ f, hf, hf' ⟩
  have known : k.val < 6 := by
    have : k'.val = k.val := by rw [hk']; exact U32.cast_Usize_val_eq _
    have six := keys_known
    rw [hs] at known
    scalar_tac
  have fits : ForThisDevice (Meaning.Updater.device model) image := {
    magic := by
      have : n0 = core_rs.image.MAGIC := ne_false e0
      rw [Firmware.magic, ← c_magic, ← this, h0, hd _ (by omega)]
    length := by
      have : n24 = r.length := ne_false e24
      rw [Spec.Firmware.length, ← len, ← this, h24, hd _ (by omega)]
    shortest := short
    longest := long
    step := by
      have : m = 0#u32 := ne_false em
      rw [← len, Nat.dvd_iff_mod_eq_zero, ← c_step, ← hm, this]; rfl
    device := by
      rw [devices, ← hd _ (by omega), ← h32]
      by_contra no
      refine e32 (UScalar.eq_of_val_eq ?_)
      rw [ha, UScalar.val_and, hbit]
      exact (bit_of _ _).mpr (by simpa using no) }
  have h_key : k.val = key image := by rw [hk, hd _ (by omega)]; rfl
  have h_older : (f != 0#u32) = true ↔ ForbidsOlder image := by
    rw [ForbidsOlder, flags, ← hd _ (by omega), ← h28]
    exact bit_is c_high hf
  have older_date (p : Nat) (le : p + 8 ≤ 128) := header_part h p 8 le (by omega)
  split
  · rename_i dev
    split
    · simp
    · rename_i free
      step as ⟨ v, hv ⟩
      step as ⟨ d, hd' ⟩
      rintro _ ⟨ ⟩
      exact ⟨ fits, h_key, h_key ▸ known, len, by rw [hv]; exact older_date 12 (by omega),
        by rw [hd']; exact older_date 4 (by omega), h_older, fun x => free (h_older.mpr x.2) ⟩
  · rename_i vendor
    step as ⟨ v, hv ⟩
    step as ⟨ d, hd' ⟩
    rintro _ ⟨ ⟩
    exact ⟨ fits, h_key, h_key ▸ known, len, by rw [hv]; exact older_date 12 (by omega),
      by rw [hd']; exact older_date 4 (by omega), h_older,
      fun x => vendor (UScalar.eq_of_val_eq (h_key.trans x.1)) ⟩

/-- The keys in the program are the ones in the specification. -/
theorem same_keys : core_rs.image.KEYS.val.map (fun k =>
    (ofBigEndian (bytes (k.val.take 32)), ofBigEndian (bytes (k.val.drop 32)))) = keys := by
  unfold core_rs.image.KEYS
  decide +kernel

theorem signed_by_spec {V : Type} (inst : Verifier V) (verifier : V)
    (law : Meaning.Updater.VerifierLaw inst verifier) (r : Reading) (image : List UInt8)
    (h : Read r image) (whole : 0x4000 ≤ image.length) (k : U32) (known : k.val < 6) :
    Reading.signed_by inst r verifier k ⦃ yes => yes = true →
      SignedBy (keys[k.val]'known) (digest image) (signature image) ⦄ := by
  unfold Reading.signed_by
  have half : core_rs.image.SIGNATURE_IN_HEADER.val = 64 := by
    unfold core_rs.image.SIGNATURE_IN_HEADER; rfl
  step as ⟨ a, back, ha, hb ⟩
  step as ⟨ s, hs ⟩
  have ls : s.val.length = 64 := by simp [hs, half]
  rw [copy_whole _ _ _ (by simp [ha, ls])]
  simp only [Std.bind_ok]
  step as ⟨ i, hi ⟩
  have hi : i.val = k.val := by rw [hi]; exact U32.cast_Usize_val_eq _
  step as ⟨ key, h_known ⟩
  step with finish_twice_spec _ _ h.signed as ⟨ d, hd ⟩
  apply WP.spec_mono (law.verify _ _ _)
  intro yes accepted e
  have it := accepted e
  have h_key : (ofBigEndian (bytes (key.val.take 32)), ofBigEndian (bytes (key.val.drop 32))) =
      keys[k.val]'known := by
    have := congrArg (·[k.val]?) same_keys
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (l := keys) known, List.getElem?_eq_getElem
      (by rw [core_rs.image.KEYS.property]; exact known)] at this
    rw [h_known]
    simpa [hi] using this
  have h_sig : bytes (back s).val = signature image := by
    rw [hb, Array.from_slice_val _ _ (by simp [ls]), hs, Array.val_to_slice, half]
    have : bytes (r.header.val.drop 64) = part (bytes r.header.val) 64 64 := by
      rw [part, List.take_of_length_le (by simp [bytes])]; simp [bytes]
    rw [this, header_part h 64 64 (by omega) whole]; rfl
  rw [h_key, hd, h_sig] at it
  exact it

end Proofs
