import OxivaultSigner.Proofs.Hash
import OxivaultSigner.Spec.Hmac

/-!
# HMAC and PBKDF2

An `Hmac` holds two hashers that have taken in the two masked key blocks. PBKDF2 is a loop, and its
invariant is that `last` is the last U and `sum` the exclusive or of all of them so far.
-/

open Aeneas Aeneas.Std Result core_rs core_rs.hmac Spec

namespace Proofs

theorem byte_xor (a b : U8) : Meaning.byte (a ^^^ b) = Meaning.byte a ^^^ Meaning.byte b := by
  simp only [Meaning.byte, UScalar.bv_xor]; rfl

/-! ## The masks -/

/-- Setting place `n` of a list of which the first `n` are right makes the first `n + 1` right. -/
theorem take_next {l : List U8} {right : List UInt8} {n : Nat} (x : U8) (hl : n < l.length)
    (hr : n < right.length) (done : Meaning.bytes (l.take n) = right.take n)
    (hx : Meaning.byte x = right[n]) :
    Meaning.bytes ((l.set n x).take (n + 1)) = right.take (n + 1) := by
  rw [take_set_succ _ _ _ hl, Meaning.bytes, List.map_append]
  refine (congrArg₂ (· ++ ·) done rfl).trans ?_
  rw [List.take_add_one, List.getElem?_eq_getElem hr]
  simp [hx]

@[step]
theorem mask_loop_spec (iter : core.ops.range.Range Usize) (block : Array U8 128#usize) (m : U8)
    (masked : Array U8 128#usize) (h_end : iter.end.val = 128) (h_start : iter.start.val ≤ 128)
    (done : Meaning.bytes (masked.val.take iter.start.val) =
      (xorBytes (Meaning.bytes block.val) (List.replicate 128 (Meaning.byte m))).take
        iter.start.val) :
    mask_loop iter block m masked ⦃ r =>
      Meaning.bytes r.val =
        xorBytes (Meaning.bytes block.val) (List.replicate 128 (Meaning.byte m)) ⦄ := by
  have size : (xorBytes (Meaning.bytes block.val)
      (List.replicate 128 (Meaning.byte m))).length = 128 := by
    simp [xorBytes, Meaning.bytes]
  unfold mask_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ x, hx ⟩
    simp only [lift, Std.bind_ok]
    step as ⟨ next, h_next ⟩
    refine mask_loop_spec _ _ _ _ (by rw [he, h_end]) (by omega) ?_
    rw [h_next, hs, Array.set_val_eq]
    refine take_next _ (by simp; omega) (by omega) done ?_
    rw [byte_xor, hx]
    simp only [xorBytes, Meaning.bytes, List.getElem_zipWith, List.getElem_map,
      List.getElem_replicate]
  · simp only [WP.spec_ok]
    have : iter.start.val = 128 := by omega
    rw [this, List.take_of_length_le (by simp), List.take_of_length_le (by omega)] at done
    exact done
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem mask_spec (block : Array U8 128#usize) (m : U8) :
    mask block m ⦃ r => Meaning.bytes r.val =
      xorBytes (Meaning.bytes block.val) (List.replicate 128 (Meaning.byte m)) ⦄ := by
  unfold mask
  exact mask_loop_spec _ _ _ _ (by simp [BLOCK]) (by simp) (by simp [Meaning.bytes])

@[step]
theorem xor_loop_spec (iter : core.ops.range.Range Usize) (a b both : Array U8 64#usize)
    (h_end : iter.end.val = 64) (h_start : iter.start.val ≤ 64)
    (done : Meaning.bytes (both.val.take iter.start.val) =
      (xorBytes (Meaning.bytes a.val) (Meaning.bytes b.val)).take iter.start.val) :
    xor_loop iter a b both ⦃ r =>
      Meaning.bytes r.val = xorBytes (Meaning.bytes a.val) (Meaning.bytes b.val) ⦄ := by
  have size : (xorBytes (Meaning.bytes a.val) (Meaning.bytes b.val)).length = 64 := by
    simp [xorBytes, Meaning.bytes]
  unfold xor_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only
    step as ⟨ x, hx ⟩
    step as ⟨ y, hy ⟩
    simp only [lift, Std.bind_ok]
    step as ⟨ next, h_next ⟩
    refine xor_loop_spec _ _ _ _ (by rw [he, h_end]) (by omega) ?_
    rw [h_next, hs, Array.set_val_eq]
    refine take_next _ (by simp; omega) (by omega) done ?_
    rw [byte_xor, hx, hy]
    simp [xorBytes, Meaning.bytes]
  · simp only [WP.spec_ok]
    have : iter.start.val = 64 := by omega
    rw [this, List.take_of_length_le (by simp), List.take_of_length_le (by omega)] at done
    exact done
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

@[step]
theorem xor_spec (a b : Array U8 64#usize) :
    core_rs.hmac.xor a b ⦃ r =>
      Meaning.bytes r.val = xorBytes (Meaning.bytes a.val) (Meaning.bytes b.val) ⦄ := by
  unfold core_rs.hmac.xor
  exact xor_loop_spec _ _ _ _ (by simp) (by simp) (by simp [Meaning.bytes])

/-! ## HMAC -/

/-- Writing over the start of a block of zeros. -/
theorem over_zeros (new : List U8) (n : Nat) (h : new.length ≤ n) :
    Meaning.bytes ((List.replicate n 0#u8).setSlice! 0 new) =
      Meaning.bytes new ++ List.replicate (n - (Meaning.bytes new).length) 0 := by
  have : (List.replicate n 0#u8).setSlice! 0 new = new ++ List.replicate (n - new.length) 0#u8 := by
    simp [List.setSlice!, h]
  rw [this]
  simp [Meaning.bytes, Meaning.byte]

@[step]
theorem key_block_spec (key : Slice U8) :
    key_block key ⦃ r => Meaning.bytes r.val = Hmac.blockOf (Meaning.bytes key.val) ⦄ := by
  unfold key_block
  simp only [BLOCK]
  split
  · rename_i long
    have long : 128 < key.val.length := by scalar_tac
    step as ⟨ s, back, h1, h2, h_back ⟩
    step as ⟨ d, hd ⟩
    simp only [lift, Std.bind_ok]
    have e1 : s.len = d.to_slice.len := by scalar_tac
    simp only [core.slice.Slice.copy_from_slice, e1, ite_true, Std.bind_ok, WP.spec_ok]
    rw [h_back, Array.repeat_val, Array.val_to_slice]
    refine (over_zeros _ 128 (by simp)).trans ?_
    rw [hd, Hmac.blockOf, if_pos (by rw [bytes_length]; exact long)]
    rfl
  · rename_i short
    have short : key.val.length ≤ 128 := by scalar_tac
    step as ⟨ s, back, h1, h2, h_back ⟩
    have e1 : s.len = key.len := by scalar_tac
    simp only [core.slice.Slice.copy_from_slice, e1, ite_true, Std.bind_ok, WP.spec_ok]
    rw [h_back, Array.repeat_val]
    refine (over_zeros _ 128 short).trans ?_
    rw [Hmac.blockOf, if_neg (by rw [bytes_length, Hmac.B]; omega)]
    rfl

/-- An HMAC with the key `K` that has taken in `text`. -/
def Keyed (h : core_rs.hmac.Hmac) (K text : List UInt8) : Prop :=
  HashingLong h.inner (xorBytes (Hmac.blockOf K) Hmac.ipad ++ text) ∧
    HashingLong h.outer (xorBytes (Hmac.blockOf K) Hmac.opad)

@[step]
theorem hmac_new_spec (key : Slice U8) :
    core_rs.hmac.Hmac.new key ⦃ h => Keyed h (Meaning.bytes key.val) [] ⦄ := by
  unfold core_rs.hmac.Hmac.new
  step as ⟨ block, h_block ⟩
  step as ⟨ s, hs ⟩
  step as ⟨ inner, h_inner ⟩
  step as ⟨ a, ha ⟩
  simp only [lift, Std.bind_ok]
  step with update_hashing_long inner a.to_slice [] h_inner as ⟨ inner1, h_inner1 ⟩
  step as ⟨ outer, h_outer ⟩
  step as ⟨ a1, ha1 ⟩
  step with update_hashing_long outer a1.to_slice [] h_outer as ⟨ outer1, h_outer1 ⟩
  rw [Array.val_to_slice, ha, h_block, List.nil_append] at h_inner1
  rw [Array.val_to_slice, ha1, h_block, List.nil_append] at h_outer1
  exact ⟨ by rw [List.append_nil]; exact h_inner1, h_outer1 ⟩

@[step]
theorem hmac_update_spec (h : core_rs.hmac.Hmac) (bytes : Slice U8) (K text : List UInt8)
    (before : Keyed h K text) :
    core_rs.hmac.Hmac.update h bytes ⦃ h' => Keyed h' K (text ++ Meaning.bytes bytes.val) ⦄ := by
  unfold core_rs.hmac.Hmac.update
  step with update_hashing_long h.inner bytes _ before.1 as ⟨ inner, h_inner ⟩
  rw [List.append_assoc] at h_inner
  exact ⟨ h_inner, before.2 ⟩

@[step]
theorem hmac_finish_spec (h : core_rs.hmac.Hmac) (K text : List UInt8) (before : Keyed h K text) :
    core_rs.hmac.Hmac.finish h ⦃ d => Meaning.bytes d.val = hmacSha512 K text ⦄ := by
  unfold core_rs.hmac.Hmac.finish
  step with finish_long h.inner _ before.1 as ⟨ a, ha ⟩
  simp only [lift, Std.bind_ok]
  step with update_hashing_long h.outer a.to_slice _ before.2 as ⟨ outer, h_outer ⟩
  rw [Array.val_to_slice, ha] at h_outer
  exact finish_long _ _ h_outer

@[step]
theorem hmac_sha512_spec (key message : Slice U8) :
    core_rs.hmac.hmac_sha512 key message ⦃ d => Meaning.bytes d.val =
      hmacSha512 (Meaning.bytes key.val) (Meaning.bytes message.val) ⦄ := by
  unfold core_rs.hmac.hmac_sha512
  step as ⟨ keyed, h1 ⟩
  step with hmac_update_spec keyed message _ [] h1 as ⟨ keyed1, h2 ⟩
  exact hmac_finish_spec _ _ _ h2

/-! ## PBKDF2 -/

/-- One more round. -/
theorem F_succ (P S : List UInt8) (n i : Nat) (h : 1 ≤ n) :
    Pbkdf2.F P S (n + 1) i = xorBytes (Pbkdf2.F P S n i) (Pbkdf2.U P S i n) := by
  obtain ⟨ n, rfl ⟩ : ∃ m, n = m + 1 := ⟨ n - 1, by omega ⟩
  simp only [Pbkdf2.F, Nat.add_sub_cancel, List.range'_concat, List.foldl_append, List.foldl_cons,
    List.foldl_nil, Nat.one_mul, Nat.add_comm 1 n]

@[step]
theorem pbkdf2_loop_spec (iter : core.ops.range.Range U32) (keyed : core_rs.hmac.Hmac)
    (last sum : Array U8 64#usize) (P S : List UInt8) (count : Nat) (h_keyed : Keyed keyed P [])
    (start : 1 ≤ iter.start.val) (h_end : max iter.start.val iter.end.val = count)
    (h_last : Meaning.bytes last.val = Pbkdf2.U P S 1 (iter.start.val - 1))
    (h_sum : Meaning.bytes sum.val = Pbkdf2.F P S iter.start.val 1) :
    pbkdf2_hmac_sha512_loop iter keyed last sum ⦃ r =>
      Meaning.bytes r.val = Pbkdf2.F P S count 1 ⦄ := by
  unfold pbkdf2_hmac_sha512_loop
  step as ⟨ o, iter', hi ⟩
  rcases hi with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · simp only [lift, Std.bind_ok]
    step with hmac_update_spec keyed last.to_slice _ [] h_keyed as ⟨ keyed1, h1 ⟩
    step with hmac_finish_spec keyed1 _ _ h1 as ⟨ last1, h2 ⟩
    step as ⟨ sum1, h3 ⟩
    have now : Meaning.bytes last1.val = Pbkdf2.U P S 1 iter.start.val := by
      rw [h2, Array.val_to_slice, h_last, List.nil_append]
      obtain ⟨ m, hm ⟩ : ∃ m, iter.start.val = m + 1 := ⟨ iter.start.val - 1, by omega ⟩
      rw [hm]; rfl
    refine pbkdf2_loop_spec iter' keyed last1 sum1 P S count h_keyed (by omega)
      (by rw [hs, he]; omega) (by rw [hs, Nat.add_sub_cancel]; exact now) ?_
    rw [h3, h_sum, now, hs, F_succ _ _ _ _ start]
  · simp only [WP.spec_ok]
    rw [h_sum]
    congr 1
    omega
termination_by iter.end.val - iter.start.val
decreasing_by rw [he, hs]; omega

theorem F_length (P S : List UInt8) (c i : Nat) : (Pbkdf2.F P S c i).length = 64 := by
  have U_length : ∀ j, (Pbkdf2.U P S i j).length = 64 := by
    rintro (_ | j) <;> simp [Pbkdf2.U, hmacSha512]
  unfold Pbkdf2.F
  generalize List.range' 1 (c - 1) = rounds
  have start := U_length 0
  generalize Pbkdf2.U P S i 0 = first at start ⊢
  induction rounds generalizing first with
  | nil => exact start
  | cons j rounds ih => exact ih _ (by simp [xorBytes, start, U_length])

@[step]
theorem pbkdf2_spec (password label salt : Slice U8) (iterations : U32) :
    core_rs.hmac.pbkdf2_hmac_sha512 password label salt iterations ⦃ d => Meaning.bytes d.val =
      pbkdf2 (Meaning.bytes password.val) (Meaning.bytes label.val ++ Meaning.bytes salt.val)
        iterations.val 64 ⦄ := by
  unfold core_rs.hmac.pbkdf2_hmac_sha512
  step as ⟨ keyed, h_keyed ⟩
  step with hmac_update_spec keyed label _ [] h_keyed as ⟨ k1, h1 ⟩
  step with hmac_update_spec k1 salt _ _ h1 as ⟨ k2, h2 ⟩
  step as ⟨ a, ha ⟩
  simp only [lift, Std.bind_ok]
  step with hmac_update_spec k2 a.to_slice _ _ h2 as ⟨ k3, h3 ⟩
  step with hmac_finish_spec k3 _ _ h3 as ⟨ first, h_first ⟩
  have one : Meaning.bytes a.val = bigEndian 4 1 := by
    rw [ha]; simp [Meaning.bytes, core.num.U32.to_be_bytes]; decide +kernel
  rw [Array.val_to_slice, one, List.nil_append] at h_first
  have := pbkdf2_loop_spec { start := 1#u32, «end» := iterations } keyed first first
    (Meaning.bytes password.val) (Meaning.bytes label.val ++ Meaning.bytes salt.val)
    (max 1 iterations.val) h_keyed (by simp) (by simp) h_first h_first
  apply WP.spec_mono this
  intro r hr
  have none : Pbkdf2.F (Meaning.bytes password.val) (Meaning.bytes label.val ++
      Meaning.bytes salt.val) (max 1 iterations.val) 1 = Pbkdf2.F (Meaning.bytes password.val)
      (Meaning.bytes label.val ++ Meaning.bytes salt.val) iterations.val 1 := by
    simp only [Pbkdf2.F]; congr 2; omega
  rw [hr, none, pbkdf2]
  simp [Pbkdf2.hLen, List.range', F_length]

end Proofs
