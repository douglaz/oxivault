import OxivaultSigner.Generated.SharedWallet
import OxivaultSigner.Meaning.Shared
import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Proofs.Signed
import OxivaultSigner.Spec.Shared

/-! # Checking a saved proof of registration -/

open Aeneas Aeneas.Std Result core_rs
open core.result.Result (Ok Err)
open Spec.Shared Meaning
open Spec (bigEndian hmacSha512)
open Meaning.Shared shared_wallet

namespace Proofs.Shared

variable {C : Type} {inst : curve.Curve C} {c : C}

private theorem approval_key_spec (laws : CurveLaws inst c) (master : derive.Master)
    (m : Spec.Bip32.PrivateKey) (valid : Derive.IsMaster master m) :
    derive.Master.approval_key inst master c ⦃ answer =>
      match answer with
      | Ok secret => ∃ child, Spec.Bip32.derive m approvalPath = some child ∧
          bytes secret.val = bigEndian 32 child.k
      | Err _ => Spec.Bip32.derive m approvalPath = none ⦄ := by
  unfold derive.Master.approval_key
  step with Derive.child_spec laws master.key valid.valid 4294967295#u32 as ⟨ r, hr ⟩
  have reduce : Spec.Bip32.derive m approvalPath = Spec.Bip32.ckdPriv m 4294967295 := by
    simp [Spec.Bip32.derive, approvalPath]
  rw [valid.key] at hr
  rcases r with child | e
  · question_mark
    refine ⟨_, reduce.trans hr.2, ?_⟩
    exact (Derive.bigEndian_of (bytes child.secret.val) 32 (by simp [bytes_length])).symm
  · question_mark
    exact reduce.trans hr

private theorem mac_spec (laws : CurveLaws inst c) (master : derive.Master)
    (m : Spec.Bip32.PrivateKey) (valid : Derive.IsMaster master m) (labelName body : Slice U8)
    (short : labelName.val.length ≤ 20) :
    approval.approval_code inst c master labelName body ⦃ answer =>
      match answer with
      | Ok code => approvalCode m (bytes labelName.val) (bytes body.val) = some (bytes code.val)
      | Err _ => approvalCode m (bytes labelName.val) (bytes body.val) = none ⦄ := by
  unfold approval.approval_code
  step with approval_key_spec laws master m valid as ⟨ r, hr ⟩
  rcases r with secret | e
  swap
  · question_mark
    simp [approvalCode, hr]
  question_mark
  obtain ⟨child, derived, key⟩ := hr
  simp only [lift, Std.bind_ok]
  step as ⟨ mac, initial ⟩
  step with hmac_update_spec mac approval.LABEL.to_slice _ [] initial as ⟨ labelled, label ⟩
  have length : byte (UScalar.cast .U8 labelName.len) = UInt8.ofNat (bytes labelName.val).length := by
    apply UInt8.toNat_inj.mp
    change (UScalar.cast .U8 labelName.len).val = _
    rw [byte_of_usize _ (by simpa [Slice.len_val] using (show labelName.val.length < 256 by omega)),
      UInt8.toNat_ofNat', bytes_length, Nat.mod_eq_of_lt (by omega)]
    rfl
  step as ⟨ sized, size ⟩
  step as ⟨ named, namedMessage ⟩
  step as ⟨ complete, message ⟩
  step as ⟨ code, hc ⟩
  have labelBytes : bytes approval.LABEL.to_slice.val = approvalLabel := by
    unfold approval.LABEL
    decide
  have sizeBytes : bytes (Array.make 1#usize [UScalar.cast .U8 labelName.len]).to_slice.val =
      [UInt8.ofNat (bytes labelName.val).length] := by
    simp [bytes, Array.make_val, length]
  simp only [approvalCode, derived, Option.pure_def]
  rw [hc, labelBytes, sizeBytes, Array.val_to_slice, key]
  rfl

private theorem compares_prefix (iter : core.ops.range.Range Usize) (a b : Array U8 64#usize)
    (difference : U8) (endAt : iter.end.val = 64) (startAt : iter.start.val ≤ 64)
    (before : difference = 0#u8 ↔ ∀ (i : Nat) (hi : i < 64), i < iter.start.val →
      a.val[i]'(by simpa using hi) = b.val[i]'(by simpa using hi)) :
    approval.same_code_loop iter a b difference ⦃ r =>
      r = 0#u8 ↔ bytes a.val = bytes b.val ⦄ := by
  unfold approval.same_code_loop
  step as ⟨ _, _, range ⟩
  rcases range with ⟨ more, rfl, next, stop ⟩ | ⟨ done, rfl ⟩
  · simp only
    step as ⟨ x, hx ⟩
    step as ⟨ y, hy ⟩
    simp only [lift, Std.bind_ok]
    apply compares_prefix _ _ _ _ (by rw [stop, endAt]) (by omega)
    have zero : (difference ||| (x ^^^ y) = 0#u8) ↔ difference = 0#u8 ∧ x = y := by
      have zeroByte (x : U8) : x = 0#u8 ↔ byte x = 0 := byte_injective.eq_iff.symm
      have bor (a b : U8) : byte (a ||| b) = byte a ||| byte b := rfl
      rw [zeroByte, bor, byte_xor, UInt8.or_eq_zero_iff, UInt8.xor_eq_zero_iff,
        ← zeroByte, byte_injective.eq_iff]
    rw [zero, before, next, hx, hy]
    constructor
    · rintro ⟨earlier, here⟩ i bound atIndex
      by_cases lt : i < iter.start.val
      · exact earlier i bound lt
      · obtain rfl : i = iter.start.val := by omega
        exact here
    · intro h
      exact ⟨fun i hi lt => h i hi (by omega), h _ (by omega) (by omega)⟩
  · simp only [WP.spec_ok, before, bytes_injective]
    constructor
    · intro h
      apply List.ext_getElem (by simp)
      intro i hi _
      have index : i < 64 := by simpa using hi
      exact h i index (by omega)
    · intro h i hi _
      simp [h]
termination_by iter.end.val - iter.start.val
decreasing_by rw [stop, next]; omega

/-- M7. The comparison accepts exactly the specified 64-byte HMAC. The security assumption
is that a party without the dedicated key cannot compute a tag for a new message. A valid old
file can be replayed. -/
theorem m7_approval_code (laws : CurveLaws inst c) (master : derive.Master)
    (m : Spec.Bip32.PrivateKey) (valid : Derive.IsMaster master m) (labelName body : Slice U8)
    (short : labelName.val.length ≤ 20) (supplied : Array U8 64#usize) :
    approval.valid_code inst c master labelName body supplied ⦃ answer =>
      match answer with
      | Ok same => same = true ↔
          approvalCode m (bytes labelName.val) (bytes body.val) = some (bytes supplied.val)
      | Err _ => approvalCode m (bytes labelName.val) (bytes body.val) = none ⦄ := by
  unfold approval.valid_code
  step with mac_spec laws master m valid labelName body short as ⟨ r, hr ⟩
  rcases r with expected | e
  swap
  · question_mark
    exact hr
  question_mark
  unfold approval.same_code
  step with compares_prefix ⟨0#usize, 64#usize⟩ expected supplied 0#u8 rfl
    (by decide) (by simp [show (0#usize).val = 0 from rfl]) as ⟨ _, eq ⟩
  simpa [hr] using eq

private theorem printable_spec (iter : core.slice.iter.Iter U8) :
    approval.valid_name_loop iter ⦃ valid => valid = true ↔
      ∀ b ∈ iter.slice.val.drop iter.i, 32 ≤ b.val ∧ b.val ≤ 126 ⦄ := by
  unfold approval.valid_name_loop
  step as ⟨ _, rest, item ⟩
  rcases item with ⟨ bound, rfl, same, next ⟩ | ⟨ done, rfl ⟩
  · simp only
    have tail : iter.slice.val.drop iter.i = iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      List.drop_eq_getElem_cons bound
    split
    · rename_i lower
      split
      · rename_i upper
        simp only [Std.bind_ok]
        apply WP.spec_mono (printable_spec rest)
        intro valid h
        have head : 32 ≤ iter.slice.val[iter.i].val ∧ iter.slice.val[iter.i].val ≤ 126 := by scalar_tac
        exact h.trans (by rw [same, next, tail, List.forall_mem_cons]; exact (and_iff_right head).symm)
      · rename_i upper
        simp only [Std.bind_ok]
        change ok false ⦃ valid => valid = true ↔
          ∀ b ∈ iter.slice.val.drop iter.i, 32 ≤ b.val ∧ b.val ≤ 126 ⦄
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro h
        rw [tail] at h
        exact upper (by have := (h _ (List.mem_cons_self ..)).2; scalar_tac)
    · rename_i lower
      simp only [Std.bind_ok]
      change ok false ⦃ valid => valid = true ↔
        ∀ b ∈ iter.slice.val.drop iter.i, 32 ≤ b.val ∧ b.val ≤ 126 ⦄
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h
      rw [tail] at h
      exact lower (by have := (h _ (List.mem_cons_self ..)).1; scalar_tac)
  · simp [List.drop_eq_nil_of_le done]
termination_by iter.slice.val.length - iter.i
decreasing_by rw [same, next]; omega

@[step]
private theorem name_spec (labelName : Slice U8) :
    approval.valid_name labelName ⦃ valid => valid = true ↔ ApprovalName (bytes labelName.val) ⦄ := by
  unfold approval.valid_name
  simp only [core.slice.Slice.is_empty, Std.bind_ok, decide_eq_true_eq]
  split
  · rename_i empty
    simp [ApprovalName, bytes_length, show labelName.val.length = 0 by simpa using empty]
  · rename_i nonempty
    split
    · rename_i tooLong
      have : 20 < labelName.val.length := by scalar_tac
      simp [ApprovalName, bytes_length, Nat.not_le_of_lt this]
    · rename_i fits
      step as ⟨ iter, slice, position ⟩
      apply WP.spec_mono (printable_spec iter)
      intro valid h
      rw [slice, position, List.drop_zero] at h
      have long : 1 ≤ labelName.val.length := List.length_pos_iff.mpr (by simpa using nonempty)
      have short : labelName.val.length ≤ 20 := by scalar_tac
      simpa [ApprovalName, bytes_length, long, short, bytes, byte] using h

private theorem offsets_spec (length : Usize) (small : length.val < 256) :
    approval.offsets length ⦃ a b c => a.val = 8 ∧ b.val = 8 + length.val ∧ c.val = 72 + length.val ⦄ := by
  unfold approval.offsets
  simp only [lift, Std.bind_ok]
  step as ⟨ a, ha ⟩
  step as ⟨ b, hb ⟩
  step as ⟨ c, hc ⟩
  have magicLen : (Slice.len approval.APPROVAL_MAGIC.to_slice).val = 7 := by simp
  rw [magicLen] at ha
  exact ⟨by omega, by omega, by omega⟩

/-- A successful read gives a displayable name and leaves enough descriptor bytes for the
checksum. -/
theorem read_approval_spec (file : Slice U8) :
    approval.read_approval file ⦃ answer => match answer with
      | Ok saved => ApprovalName (bytes saved.«name».val) ∧ 9 ≤ saved.descriptor.val.length
      | Err _ => True ⦄ := by
  unfold approval.read_approval
  simp only [lift, Std.bind_ok]
  have magicLen : (Slice.len approval.APPROVAL_MAGIC.to_slice).val = 7 := by simp
  split
  · simp
  · rename_i long
    step as ⟨ header, _ ⟩
    rw [show core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice U8)) approval.APPROVAL_MAGIC () =
        ok approval.APPROVAL_MAGIC.to_slice from rfl, Std.bind_ok]
    have neCheck : core.cmp.PartialEq.ne.trait_default
        (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) header approval.APPROVAL_MAGIC.to_slice
        ⦃ r => r = true ↔ bytes header.val ≠ bytes approval.APPROVAL_MAGIC.to_slice.val ⦄ :=
      slice_ne_spec header approval.APPROVAL_MAGIC.to_slice
    step with neCheck as ⟨ mismatch, _ ⟩
    split
    · simp
    · rename_i same
      step as ⟨ size, _ ⟩
      have small : (UScalar.cast .Usize size).val < 256 := by scalar_tac
      step with offsets_spec _ small as ⟨ a, b, c, ha, hb, hc ⟩
      step as ⟨ throughChecksum, room ⟩
      split
      · simp
      · rename_i fits
        have enough : c.val + 9 ≤ file.val.length := by scalar_tac
        step as ⟨ labelName, _ ⟩
        step as ⟨ printable, named ⟩
        split
        swap
        · simp
        rename_i good
        simp only [Array.to_slice_mut]
        step as ⟨ code, hCode ⟩
        have sizeCode : code.val.length = 64 := by
          simp only [hCode, List.slice, List.length_take, List.length_drop]
          omega
        step as ⟨ _, _ ⟩
        step as ⟨ text, hText ⟩
        exact ⟨named.mp good, by simp [hText]; omega⟩

/-- A saved list can reach its question only with the specified code and the same binding
to the master that the full review requires. -/
theorem registered_open (laws : CurveLaws inst c) (master : derive.Master)
    (m : Spec.Bip32.PrivateKey) (valid : Derive.IsMaster master m)
    (checked : ∀ text : Slice U8, WalletSession.new inst c master text ⦃ answer =>
      match answer with
      | Ok s => s.wallet.master = master ∧ ∃ w, Encodes (bytes text.val) w ∧ Bound s.wallet m w
      | Err _ => True ⦄)
    (file : Slice U8) :
    RegisteredSession.open inst c master file ⦃ answer => match answer with
      | Ok (.Confirm session) => session.wallet.master = master ∧ ∃ saved w,
          approval.read_approval file = ok (Ok saved) ∧
          session.«name» = saved.«name» ∧ ApprovalName (bytes saved.«name».val) ∧
          Encodes (bytes saved.descriptor.val) w ∧ Bound session.wallet m w ∧
          approvalCode m (bytes saved.«name».val) (approvalBody (bytes saved.descriptor.val)) =
            some (bytes saved.code.val)
      | _ => True ⦄ := by
  unfold RegisteredSession.open
  obtain ⟨r, readFile, wellFormed⟩ := comes_back (read_approval_spec file)
  rw [readFile, Std.bind_ok]
  rcases r with saved | e
  swap
  · question_mark
  question_mark
  obtain ⟨named, long⟩ := wellFormed
  step as ⟨length, hLength⟩
  step as ⟨body, hBody⟩
  have bodyBytes : bytes body.val = approvalBody (bytes saved.descriptor.val) := by
    simp [hBody, approvalBody, bytes, List.slice, hLength]
  step with m7_approval_code laws master m valid saved.«name» body (by
    simpa only [bytes_length] using named.2.1) saved.code as ⟨r, authenticated⟩
  rcases r with right | e
  swap
  · question_mark
  question_mark
  split
  swap
  · simp
  rename_i codeMatches
  step with checked saved.descriptor as ⟨r, binding⟩
  rcases r with start | e
  swap
  · question_mark
  question_mark
  obtain ⟨same, w, decoded, bound⟩ := binding
  exact ⟨same, saved, w, rfl, rfl, named, decoded, bound, bodyBytes ▸ authenticated.mp codeMatches⟩

theorem registered_page (s : RegisteredSession) (w : Wallet) (h : Represents s.wallet.descriptor w) :
    RegisteredSession.page s ⦃ page => page.«name» = s.«name» ∧ page.required.val = w.required ∧
      page.signers.val = w.signers.length ∧ ∀ (i : Usize) signer,
        w.signers[i.val]? = some signer → ∃ fp, page.fingerprints.val[i.val]? = some fp ∧
          bytes fp.val = signer.fingerprint ⦄ := by
  unfold RegisteredSession.page SharedWallet.threshold descriptor.Descriptor.threshold
  simp only [Std.bind_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  refine ⟨h.required, h.count, ?_⟩
  intro i signer there
  obtain ⟨k, origin, pub, found, fp, _⟩ := h.entry i signer there
  use k.fingerprint
  refine ⟨?_, fp⟩
  have someIndex := (List.getElem?_eq_some_iff.mp there).1
  have most := h.valid.2.2.1
  have index : i.val < 5 := by omega
  interval_cases hi : i.val <;>
    simp_all [Array.make_val]

/-- Only Yes on the page for this session gives an approved list. -/
theorem registered_yes {s : RegisteredSession} {key : session.Key} {wallet : SharedWallet}
    (accepted : RegisteredSession.press s key = ok (.Approved wallet)) :
    key = .Approve ∧ wallet = s.wallet := by
  cases key <;> simp_all [RegisteredSession.press]

end Proofs.Shared
