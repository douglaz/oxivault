import OxivaultSigner.Generated.Review
import OxivaultSigner.Meaning.Signing
import OxivaultSigner.Proofs.Claims
import OxivaultSigner.Proofs.Der
import OxivaultSigner.Proofs.Signed
import OxivaultSigner.Proofs.Schnorr

/-! # Every signature is checked -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs.signed (Signature)
open Meaning (CurveLaws Checked AllChecked LibraryFails)

namespace Proofs.Signing

variable {C : Type} {inst : core_rs.curve.Curve C} {c : C}

/-- The signature at position `i` has been checked, and this is its encoding. -/
def Good (inst : core_rs.curve.Curve C) (c : C) (t : Spec.Transaction)
    (spent : List (Spec.Output × Spec.Key)) (i : Nat) (s : Signature) : Prop :=
  ∃ input row raw, t.inputs[i]? = some input ∧ spent[i]? = some row ∧
    Checked inst c t (spent.map (·.1)) i input row raw ∧
    Meaning.signature s = Spec.Raw.encode raw ∧ FitsBuffer s

@[step]
theorem sign_one_spec (laws : CurveLaws inst c) {file : core_rs.psbt.Psbt}
    {w : core_rs.keys.Wallet} {bytes : List UInt8} {m : Spec.Bip32.PrivateKey} {p : Spec.Psbt}
    {t : Spec.Transaction} {spent : List (Spec.Output × Spec.Key)} {ds : List Spec.Destination}
    (h : IsFile file p t) (r : Spec.Reviewable bytes (Meaning.wallet w) p t spent ds)
    {hashes : core_rs.digest.SpentHashes} (hc : Committed hashes (spent.map (·.1)))
    (same : Claims.SameOwner (Meaning.wallet w) (Spec.walletOf m) p)
    (is : Derive.IsMaster w.master m) (i : Usize) (lt : i.val < t.inputs.length) :
    core_rs.signing.sign_one inst c file w hashes i ⦃ answer =>
      match answer with
      | Ok s => Good inst c t spent i.val s
      | Err _ => LibraryFails inst c ⦄ := by
  unfold core_rs.signing.sign_one
  step with to_sign_spec h hc r i as ⟨ r1, h1 ⟩
  rcases r1 with ⟨ key, digest ⟩ | e
  swap
  · exact absurd lt (Nat.not_lt.mpr h1)
  question_mark
  obtain ⟨ m', input, o, hm, hi, hs, own, hd ⟩ := h1
  have own := Claims.spendsOwn_same same (List.mem_of_getElem? hm) own
  obtain ⟨ ⟨ k, P, at_path, is_public, origin, script ⟩, valid, - ⟩ := own.owner
  step with Derive.key_spec laws w.master m is key.path as ⟨ r2, h2 ⟩
  rcases r2 with private_key | e
  swap
  · question_mark
    rcases h2 with h2 | h2
    · exact absurd valid h2
    · have at_path : Spec.Bip32.derive m (Meaning.path key.path).numbers = some k := at_path
      rw [h2] at at_path; cases at_path
  question_mark
  obtain ⟨ -, -, h2 ⟩ := h2
  obtain rfl : Meaning.privateKey private_key = k :=
    Option.some.inj (h2.symm.trans at_path)
  split
  · rename_i tap
    have path : (Meaning.key key).path.taproot = true := tap
    have output : o.script = Meaning.bytes key.tap_script.val := by
      rw [own.owner.2.2.2.1]
      simp [Meaning.key, tap]
    have valid_script : Spec.Taproot.script (Meaning.number private_key.secret) =
        some (Meaning.bytes key.tap_script.val) := by
      simp only [Spec.spendingScript, path, ite_true] at script
      rw [← own.owner.2.2.2.1, output] at script
      exact script
    step with checked_schnorr_spec laws private_key.secret key.tap_script digest valid_script
      as ⟨ r, check ⟩
    rcases r with raw | e
    swap
    · question_mark
      exact .inl check
    question_mark
    simp only [tap, ite_true] at hd
    step as ⟨ dst, back, hdst, _, hb ⟩
    simp only [lift, Std.bind_ok]
    rw [Derive.copy_whole _ _ _ (by simp [hdst, core_rs.signed.Signature.EMPTY])]
    simp only [Std.bind_ok, WP.spec_ok]
    refine ⟨input, _, .schnorr (Meaning.bytes raw.val), hi, hs, ⟨path, ?_⟩, ?_, ?_⟩
    · rw [output, ← hd]
      exact check.2
    · simp [Meaning.signature, Spec.Raw.encode, hb, List.setSlice!, Array.val_to_slice]
      rw [List.take_of_length_le (by simp)]
    · simp [FitsBuffer]
  rename_i not_tap
  have legacy := Bool.eq_false_iff.mpr not_tap
  simp only [legacy, Bool.false_eq_true, ite_false] at hd
  have pk : (Meaning.key key).publicKey = Meaning.bytes key.public_key.val := by
    simp [Meaning.key, Spec.originKey, legacy]
  have purpose : (Meaning.key key).path.taproot = false := legacy
  rw [pk, purpose] at origin
  simp only [Spec.originKey, Bool.false_eq_true, ite_false] at origin
  subst P
  obtain ⟨ answer, made, - ⟩ := comes_back (laws.sign private_key.secret digest)
  simp only [core_rs.derive.PrivateKey.sign, made, Std.bind_ok]
  rcases answer with _ | raw
  · question_mark
    exact .inr ⟨ _, digest, key.public_key, is_public, .inl made ⟩
  question_mark
  obtain ⟨ accepted, asked, h3 ⟩ := comes_back (laws.verify key.public_key digest raw)
  simp only [asked, Std.bind_ok]
  cases accepted
  · simp only [Bool.false_eq_true, if_false, WP.spec_ok]
    exact .inr ⟨ _, digest, key.public_key, is_public, .inr ⟨ raw, made, asked ⟩ ⟩
  · simp only [if_true]
    step with Der.encode_spec raw as ⟨ s, h4, h5, h6 ⟩
    have dig : Meaning.bytes digest.val = Meaning.digestFor t input (o, Meaning.key key) := by
      simp only [Meaning.digestFor, pk, hd]
    refine ⟨ input, _, .ecdsa (Meaning.bytes raw.val), hi, hs,
      ⟨ purpose, ⟨ _, _, _, asked, pk.symm, dig, rfl ⟩, ?_ ⟩, h4, h5, h6 ⟩
    have signed := h3 rfl
    rw [dig, ← pk] at signed
    exact signed

/-- For each of the first `n` inputs, the memory holds a good signature. -/
def GoodUpTo (inst : core_rs.curve.Curve C) (c : C) (t : Spec.Transaction)
    (spent : List (Spec.Output × Spec.Key)) (n : Nat) (space : Slice Signature) : Prop :=
  ∀ i < n, ∃ s, space.val[i]? = some s ∧ Good inst c t spent i s

theorem sign_all_loop_spec (laws : CurveLaws inst c) {file : core_rs.psbt.Psbt}
    {w : core_rs.keys.Wallet} {bytes : List UInt8} {m : Spec.Bip32.PrivateKey} {p : Spec.Psbt}
    {t : Spec.Transaction} {spent : List (Spec.Output × Spec.Key)} {ds : List Spec.Destination}
    (h : IsFile file p t) (r : Spec.Reviewable bytes (Meaning.wallet w) p t spent ds)
    {hashes : core_rs.digest.SpentHashes} (hc : Committed hashes (spent.map (·.1)))
    (same : Claims.SameOwner (Meaning.wallet w) (Spec.walletOf m) p)
    (is : Derive.IsMaster w.master m) (iter : core.ops.range.Range Usize)
    (hn : iter.end.val = t.inputs.length) (space : Slice Signature)
    (done : GoodUpTo inst c t spent iter.start.val space) :
    core_rs.signing.sign_all_loop inst iter c file.head file.transaction.version
      file.transaction.input_count file.transaction.inputs file.transaction.output_count
      file.transaction.outputs file.transaction.lock_time file.transaction.maps file.inputs file.outputs w.master
      w.fingerprint w.keys hashes space ⦃ answer space' => space'.val.length = space.val.length ∧
      match answer with
      | Ok _ => GoodUpTo inst c t spent t.inputs.length space'
      | Err _ => space.val.length < t.inputs.length ∨ LibraryFails inst c ⦄ := by
  unfold core_rs.signing.sign_all_loop
  step as ⟨ o, iter1, h1 ⟩
  rcases h1 with ⟨ hlt, rfl, hs, he ⟩ | ⟨ hge, rfl ⟩
  · show (if _ then _ else _) ⦃ _ ⦄
    split
    · rename_i full
      simp only [WP.spec_ok, WP.uncurry'_pair, true_and]
      left
      have : space.val.length ≤ iter.start.val := by simpa using full
      omega
    rename_i room
    have room : iter.start.val < space.val.length := by simpa using room
    step with sign_one_spec laws h r hc same is iter.start (by omega) as ⟨ r1, h2 ⟩
    rcases r1 with s | e
    swap
    · question_mark
      exact ⟨ rfl, .inr h2 ⟩
    question_mark
    step as ⟨ space1, h3 ⟩
    have h3 : space1.val = space.val.set iter.start.val s := by rw [h3]; simp
    have length : space1.val.length = space.val.length := by rw [h3, List.length_set]
    apply WP.spec_mono (sign_all_loop_spec laws h r hc same is iter1 (by rw [he, hn]) space1 ?_)
    · rintro ⟨ answer, space' ⟩ h4
      rw [length] at h4
      exact h4
    · intro i lt
      rw [hs] at lt
      rw [h3, List.getElem?_set]
      split
      · rename_i e
        exact ⟨ s, rfl, e ▸ h2 ⟩
      · exact done i (by omega)
  · simp only [WP.spec_ok, WP.uncurry'_pair, true_and]
    exact fun i lt => done i (by omega)
termination_by iter.end.val - iter.start.val
decreasing_by all_goals (rw [he, hs]; omega)

/-- Pairs up two lists where each row has a partner. -/
theorem collect {α β γ δ : Type} {P : α → γ → Prop} {Q : β → Prop} {f : β → δ} {g : γ → δ}
    (a : List α) (b : List β) (h : ∀ (i : Nat) (x : α), a[i]? = some x →
      ∃ s raw, b[i]? = some s ∧ P x raw ∧ f s = g raw ∧ Q s) :
    ∃ raws, List.Forall₂ P a raws ∧ (b.take a.length).map f = raws.map g ∧
      ∀ s ∈ b.take a.length, Q s := by
  induction a generalizing b with
  | nil => exact ⟨ [], .nil, by simp, by simp ⟩
  | cons x a ih =>
    obtain ⟨ s, raw, at_0, p, e, q ⟩ := h 0 x rfl
    rcases b with _ | ⟨ s', b ⟩
    · cases at_0
    obtain rfl := Option.some.inj at_0
    obtain ⟨ raws, h1, h2, h3 ⟩ := ih b fun i y hy => h (i + 1) y hy
    exact ⟨ raw :: raws, .cons p h1, by simp [e, h2], by simpa using ⟨ q, h3 ⟩ ⟩

theorem sign_spec (laws : CurveLaws inst c) {request : core_rs.review.SigningRequest}
    {bytes : List UInt8} {m : Spec.Bip32.PrivateKey} {p : Spec.Psbt}
    {t : Spec.Transaction} {spent : List (Spec.Output × Spec.Key)} {ds : List Spec.Destination}
    (h : IsFile request.file p t)
    (r : Spec.Reviewable bytes (Meaning.wallet request.wallet) p t spent ds)
    (hc : Committed request.hashes (spent.map (·.1)))
    (same : Claims.SameOwner (Meaning.wallet request.wallet) (Spec.walletOf m) p)
    (is : Derive.IsMaster request.wallet.master m) (space : Slice Signature) (out : Slice U8) :
    let owners := spent.map (·.2)
    core_rs.review.SigningRequest.sign inst request c space out ⦃ answer _ out' =>
      out'.val.length = out.val.length ∧
      match answer with
      | Ok length => ∃ raws, AllChecked inst c t spent raws ∧
          p.Signable owners (raws.map Spec.Raw.encode) ∧ length.val ≤ out.val.length ∧
          (Meaning.bytes out'.val).take length.val = (p.sign owners (raws.map Spec.Raw.encode)).bytes
      | Err _ =>
          (out' = out ∧ (space.val.length < t.inputs.length ∨ LibraryFails inst c)) ∨
          ∃ raws, AllChecked inst c t spent raws ∧
            ¬ (p.Signable owners (raws.map Spec.Raw.encode) ∧
              (p.sign owners (raws.map Spec.Raw.encode)).bytes.length ≤ out.val.length) ⦄ := by
  intro owners
  have count := h.transaction.input_count
  unfold core_rs.review.SigningRequest.sign core_rs.signing.sign_all
  simp only [core_rs.psbt.Psbt.impl.transaction, Std.bind_ok,
    core_rs.unsigned.UnsignedTransaction.impl.input_count, core_rs.review.SigningRequest.input_count]
  step with sign_all_loop_spec laws h r hc same is
    { start := 0#usize, «end» := request.file.transaction.input_count } count space
    (fun i lt => absurd lt (by simp)) as ⟨ answer, space', length, h1 ⟩
  rcases answer with u | e
  swap
  · question_mark
    exact ⟨ rfl, .inl ⟨ rfl, h1 ⟩ ⟩
  question_mark
  have rows : t.inputs.length = spent.length := by
    have := r.spends.length_eq
    rw [List.length_zip, h.valid.inputMaps, Nat.min_self] at this
    exact this
  obtain ⟨ raws, checked, ders, fit ⟩ := collect (P := fun ((input, i), row) raw =>
      Checked inst c t (spent.map (·.1)) i input row raw) (Q := FitsBuffer)
      (f := Meaning.signature) (g := Spec.Raw.encode) (t.inputs.zipIdx.zip spent) space'.val (by
    rintro i ⟨ ⟨ input, j ⟩, row ⟩ at_i
    obtain ⟨ pair, hr ⟩ := List.getElem?_zip_eq_some.mp at_i
    obtain ⟨ lt, eq ⟩ := List.getElem?_eq_some_iff.mp pair
    have lt' : i < t.inputs.length := by simpa using lt
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at eq
    obtain ⟨ rfl, rfl ⟩ := eq
    have hi := List.getElem?_eq_getElem lt'
    obtain ⟨ s, at_s, input', row', raw, hi', hr', c1, c2, c3 ⟩ :=
      h1 i (List.getElem?_eq_some_iff.mp hi).1
    obtain rfl := Option.some.inj (hi.symm.trans hi')
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    exact ⟨ s, raw, at_s, c1, c2, c3 ⟩)
  have n_rows : (t.inputs.zipIdx.zip spent).length = t.inputs.length := by simp [rows]
  rw [n_rows] at ders fit
  have enough : t.inputs.length ≤ space'.val.length := by
    by_contra few
    obtain ⟨ s, at_s, - ⟩ := h1 space'.val.length (by omega)
    simp at at_s
  step as ⟨ s, hs ⟩
  have hs : s.val = space'.val.take t.inputs.length := by rw [← count]; simpa using hs
  step with write_spec h r s out as ⟨ answer, out', length', h2 ⟩
  rw [hs, ders] at h2
  refine ⟨ length', ?_ ⟩
  rcases answer with n | e
  · obtain ⟨ -, h3, h4, h5 ⟩ := h2
    exact ⟨ raws, checked, h3, h4, h5 ⟩
  · exact .inr ⟨ raws, checked, fun ⟨ h3, h4 ⟩ => Nat.not_lt.mpr h4 (h2 fit h3) ⟩

theorem checked_length {t : Spec.Transaction} {spent : List (Spec.Output × Spec.Key)}
    {raws : List Spec.Raw} (h : AllChecked inst c t spent raws) :
    ∀ raw ∈ raws, raw.encode.length ≤ 72 := by
  intro raw mem
  obtain ⟨ i, lt, rfl ⟩ := List.getElem_of_mem mem
  have check := (List.forall₂_iff_get.mp h).2 i (by rw [h.length_eq]; exact lt) lt
  simp only [List.get_eq_getElem] at check
  generalize raws[i] = r at check ⊢
  rcases r with raw | raw
  · apply Der.der_length
    obtain ⟨ -, -, s, -, -, -, e ⟩ := check.2.accepted
    rw [← e]; simp [Meaning.bytes]
  · have len := check.2.signed.1
    simp [Spec.Raw.encode, len]

end Proofs.Signing
