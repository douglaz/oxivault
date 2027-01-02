import OxivaultSigner.Generated.MessageReview
import OxivaultSigner.Proofs.Message
import OxivaultSigner.Proofs.Signing
import OxivaultSigner.Proofs.Apart
import OxivaultSigner.Proofs.SharedHistory

/-! # Message approval, from the first page to a checked signature -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs.message_review
open Meaning (CurveLaws bytes)
open Spec

namespace Proofs.Message

theorem generic_field {file : core_rs.psbt.Psbt} {p : Spec.Psbt} {t : Transaction}
    (valid : IsFile file p t) :
    core_rs.message_review.Psbt.generic_message file ⦃ r => match r with
      | Ok found => p.global.Has 9 (found.map fun s => bytes s.val)
      | Err _ => ∀ v, ¬ p.global.Has 9 v ⦄ := by
  have size := congrArg List.length valid.head
  rw [bytes_length, List.length_append, show magic.length = 5 from rfl] at size
  unfold core_rs.message_review.Psbt.generic_message
  step as ⟨global, hg⟩
  have read : bytes global.val = p.global.bytes ++ [] := by
    rw [hg, List.append_nil]
    unfold bytes
    rw [List.map_drop]
    change (bytes file.head.val).drop 5 = _
    rw [valid.head]
    change (magic ++ p.global.bytes).drop magic.length = _
    exact List.drop_left
  exact find_spec global 9#u64 p.global [] valid.valid.global read

def Printable (l : List U8) : Prop :=
  ∀ b ∈ l, b.val = 10 ∨ (32 ≤ b.val ∧ b.val ≤ 126)

theorem text_loop (iter : core.slice.iter.Iter U8) :
    check_text_loop iter ⦃ r => match r with
      | Ok _ => Printable (iter.slice.val.drop iter.i)
      | Err _ => True ⦄ := by
  unfold check_text_loop
  step as ⟨o, iter', h⟩
  rcases h with ⟨lt, rfl, hi, hs⟩ | ⟨ge, rfl⟩
  · simp only
    rw [List.drop_eq_getElem_cons lt]
    generalize iter.slice.val[iter.i] = b
    have again := text_loop iter'
    rw [hi, hs] at again
    have next (good : b.val = 10 ∨ (32 ≤ b.val ∧ b.val ≤ 126)) :
        check_text_loop iter' ⦃ r => match r with
          | Ok _ => Printable (b :: iter.slice.val.drop (iter.i + 1))
          | Err _ => True ⦄ := by
      apply WP.spec_mono again
      rintro (v | e) h
      · simpa [Printable, good] using h
      · trivial
    split
    · split
      · split
        · simp only [Std.bind_ok]
          exact next (by scalar_tac)
        · simp
      · simp
    · exact next (by scalar_tac)
  · simp [List.drop_eq_nil_of_le ge, Printable]
termination_by iter.slice.val.length - iter.i
decreasing_by rw [hi, hs]; omega

variable {C : Type} {inst : core_rs.curve.Curve C} {c : C}

structure Ready (s : MessageSession) (master : core_rs.derive.Master)
    (m : Bip32.PrivateKey) (path : core_rs.derive.KeyPath) (text : Slice U8) : Prop where
  same : s.request.master = master
  path_eq : s.request.key.path = path
  text_eq : s.request.text = text
  start : s.position.val = 0
  count : s.count.val = 3 + (cut 60 (bytes text.val)).length
  size : 0 < text.val.length ∧ text.val.length ≤ 240
  printable : Printable text.val
  valid : (Meaning.path path).Valid
  own : (walletOf m).HasKey (Meaning.key s.request.key)
  shown : ∃ a, Holds s.address a ∧ IsAddress (Meaning.key s.request.key).script a

theorem start (laws : CurveLaws inst c) (master : core_rs.derive.Master)
    (m : Bip32.PrivateKey) (is : Derive.IsMaster master m) (path : core_rs.derive.KeyPath)
    (text : Slice U8) :
    MessageSession.new inst c master path text ⦃ r => match r with
      | Ok s => Ready s master m path text
      | Err _ => True ⦄ := by
  unfold MessageSession.new
  simp only [MAX_MESSAGE, PER_PAGE]
  step as ⟨empty, he⟩
  split
  · simp
  rename_i nonempty
  split
  · simp
  rename_i small
  have size : 0 < text.val.length ∧ text.val.length ≤ 240 := by scalar_tac
  unfold check_text
  step as ⟨iter, i, s⟩
  step with text_loop iter as ⟨r, valid⟩
  rw [i, s, List.drop_zero] at valid
  rcases r with _ | e
  swap
  · question_mark
  question_mark
  step with Claims.derive_one_valid_spec laws master m is path as ⟨r, key⟩
  rcases r with k | e
  swap
  · question_mark
  question_mark
  obtain ⟨same, own, path_ok⟩ := key
  simp only [lift, Std.bind_ok]
  split
  · rename_i tap
    step with address_spec _ as ⟨r, addr⟩
    rcases r with a | e
    swap
    · question_mark
    question_mark
    obtain ⟨str, address, holds⟩ := addr
    step as ⟨n, hn⟩
    step as ⟨q, hq⟩
    step as ⟨count, hc⟩
    refine ⟨rfl, same, rfl, rfl, ?_, size, valid, path_ok, own, str, holds, ?_⟩
    · rw [cut_length, bytes_length]; scalar_tac
    · simpa [Meaning.key, tap, Array.val_to_slice] using address
  · rename_i legacy
    step as ⟨script, hs⟩
    step with address_spec _ as ⟨r, addr⟩
    rcases r with a | e
    swap
    · question_mark
    question_mark
    obtain ⟨str, address, holds⟩ := addr
    step as ⟨n, hn⟩
    step as ⟨q, hq⟩
    step as ⟨count, hc⟩
    refine ⟨rfl, same, rfl, rfl, ?_, size, valid, path_ok, own, str, holds, ?_⟩
    · rw [cut_length, bytes_length]; scalar_tac
    · simpa [Meaning.key, legacy, Array.val_to_slice, hs] using address

/-- The message portions of the review concatenate to exactly the supplied bytes. -/
theorem recover (l : List UInt8) : (cut 60 l).flatten = l :=
  Pages.cut_flatten 60 (by decide) l

theorem different {l r : List UInt8} (ne : l ≠ r) : cut 60 l ≠ cut 60 r :=
  fun eq => ne (Pages.cut_injective (by decide) eq)

theorem fields (s : MessageSession) :
    MessageSession.impl.position s = ok s.position ∧
    MessageSession.page_count s = ok s.count ∧ MessageSession.key s = ok s.request.key :=
  ⟨rfl, rfl, rfl⟩

def Shows (s : MessageSession) : MessagePage → Prop
  | .Notice => s.position.val = 0
  | .Address a path => s.position.val = 1 ∧ a = s.address ∧ path = s.request.key.path
  | .Body part =>
      let pieces := cut 60 (bytes s.request.text.val)
      2 ≤ s.position.val ∧ s.position.val - 2 < pieces.length ∧
      bytes part.val = pieces.getD (s.position.val - 2) []
  | .Question => s.position.val + 1 = s.count.val

theorem page (s : MessageSession) (inside : s.position.val < s.count.val)
    (size : s.request.text.val.length ≤ 240)
    (count : s.count.val = 3 + (cut 60 (bytes s.request.text.val)).length) :
    MessageSession.page s ⦃ p => Shows s p ⦄ := by
  unfold MessageSession.page
  simp only [PER_PAGE]
  split
  · simp [Shows, *]
  split
  · simp [Shows, *]
  step as ⟨i, hi⟩
  split
  · simp [Shows]; scalar_tac
  have pos : 2 ≤ s.position.val := by scalar_tac
  have bound : s.position.val - 2 < (cut 60 (bytes s.request.text.val)).length := by scalar_tac
  have start := cut_inside (by decide) bound
  rw [bytes_length] at start
  step as ⟨n, hn⟩
  step as ⟨first, hf⟩
  step as ⟨last, hl⟩
  have eq : first.val = 60 * (s.position.val - 2) := by scalar_tac
  split
  · step as ⟨part, hp⟩
    refine ⟨pos, bound, ?_⟩
    rw [cut_get bound, hp, eq, List.take_of_length_le (by rw [List.length_drop, bytes_length]; scalar_tac)]
    simp [bytes]
  · step as ⟨part, hp⟩
    refine ⟨pos, bound, ?_⟩
    rw [cut_get bound, hp]
    have span : last.val - first.val = 60 := by scalar_tac
    simp [bytes, List.slice, ← eq, span]

theorem press (s : MessageSession) (key : core_rs.session.Key)
    (inside : s.position.val < s.count.val) :
    MessageSession.press s key ⦃ r => match r with
      | .Reading next => next.request = s.request ∧ next.address = s.address ∧
          next.count = s.count ∧ next.position.val < s.count.val ∧
          next.position.val ≤ s.position.val + 1
      | .Approved request => key = .Approve ∧ s.position.val + 1 = s.count.val ∧
          request = s.request
      | .Cancelled => key = .Cancel ⦄ := by
  unfold MessageSession.press
  cases key
  · simp only
    step as ⟨i, hi⟩
    split <;> simp <;> scalar_tac
  · simp only
    split
    · step as ⟨i, hi⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp [inside]
  · simp only
    step as ⟨i, hi⟩
    split <;> simp [inside]; scalar_tac
  · simp

def advances (s : MessageSession) (key : core_rs.session.Key) (t : MessageSession) :=
  MessageSession.press s key = ok (.Reading t)

theorem history {first last : MessageSession} {seen : List MessageSession}
    {button : core_rs.session.Key} {request : MessageRequest} {master m path text}
    (ready : Ready first master m path text)
    (walk : Meaning.Shared.Walk advances first last seen)
    (approved : MessageSession.press last button = ok (.Approved request)) :
    button = .Approve ∧ request = first.request ∧ last.position.val + 1 = first.count.val ∧
    ∀ i < first.count.val, ∃ s ∈ seen, s.request = first.request ∧ s.address = first.address ∧
      s.count = first.count ∧ s.position.val = i ∧ ∃ p, MessageSession.page s = ok p ∧ Shows s p := by
  let valid := fun s : MessageSession =>
    s.request = first.request ∧ s.address = first.address ∧ s.count = first.count ∧
    s.position.val < first.count.val
  have move : ∀ s k t, valid s → advances s k t → valid t ∧ t.position.val ≤ s.position.val + 1 := by
    rintro s k t ⟨same, address, count, lt⟩ next
    obtain ⟨answer, e, result⟩ := comes_back (press s k (by rw [count]; exact lt))
    obtain rfl := Result.ok_injective (e.symm.trans next)
    obtain ⟨review, displayed, size, bound, advance⟩ := result
    exact ⟨⟨review.trans same, displayed.trans address, size.trans count, by rw [← count]; exact bound⟩,
      advance⟩
  obtain ⟨⟨same, _, count, lt⟩, all⟩ := Shared.visits walk (fun s => s.position.val) valid ready.start
    ⟨rfl, rfl, rfl, by rw [ready.start, ready.count]; omega⟩ move
  obtain ⟨answer, e, result⟩ := comes_back (press last button (by rw [count]; exact lt))
  obtain rfl := Result.ok_injective (e.symm.trans approved)
  obtain ⟨approve, final, original⟩ := result
  rw [count] at final
  refine ⟨approve, original.trans same, final, ?_⟩
  intro i le
  obtain ⟨s, mem, ⟨review, address, size, bound⟩, pos⟩ := all i (by omega)
  refine ⟨s, mem, review, address, size, pos, ?_⟩
  exact comes_back (page s (by rw [size]; exact bound)
    (by rw [review, ready.text_eq]; exact ready.size.2) (by rw [size, review, ready.text_eq, ready.count]))

theorem cancel (s : MessageSession) : MessageSession.press s .Cancel = ok .Cancelled := rfl

/-- The verified signature is over the digest of these bytes, with the key shown at review. -/
def Verified (inst : core_rs.curve.Curve C) (c : C) (key : Spec.Key) (text encoded : List UInt8) :=
  let digest := Spec.Message.digest text key
  if key.path.taproot then Meaning.TapChecked inst c (key.script.drop 2) digest encoded
  else ∃ publicPoint d raw, inst.verify c publicPoint d raw = ok true ∧ bytes publicPoint.val = key.publicKey ∧
    bytes d.val = digest ∧ encoded = Spec.der (bytes raw.val) ∧
    Spec.Secp256k1.Signed key.publicKey digest (bytes raw.val)

theorem sign (laws : CurveLaws inst c) (req : MessageRequest) (m : Bip32.PrivateKey)
    (is : Derive.IsMaster req.master m) (own : (walletOf m).HasKey (Meaning.key req.key)) :
    MessageRequest.sign inst req c ⦃ r => match r with
      | Ok (encoded, len) => len.val ≤ 72 ∧ Verified inst c (Meaning.key req.key) (bytes req.text.val)
          (bytes (encoded.val.take len.val))
      | Err _ => True ⦄ := by
  unfold MessageRequest.sign
  step with Theorems.message_digest req.text req.key as ⟨id, digest, _, hd⟩
  step with Derive.key_spec laws req.master m is req.key.path as ⟨r, derived⟩
  rcases r with sk | e
  swap
  · question_mark
  question_mark
  obtain ⟨k, P, hk, pub, pk, script⟩ := own
  obtain rfl : Meaning.privateKey sk = k := Option.some.inj (derived.2.2.symm.trans hk)
  split
  · rename_i tap
    have owned : Spec.Taproot.script (Meaning.number sk.secret) = some (bytes req.key.tap_script.val) := by
      simpa [spendingScript, Meaning.key, Meaning.path, Meaning.privateKey, tap] using script
    step with Signing.checked_schnorr_spec laws sk.secret req.key.tap_script digest owned as ⟨r, good⟩
    rcases r with raw | e
    swap
    · question_mark
    question_mark
    step as ⟨dst, back, hdst, _, hb⟩
    simp only [lift, Std.bind_ok]
    rw [Derive.copy_whole _ _ _ (by simp [hdst])]
    simp only [Std.bind_ok, WP.spec_ok]
    refine ⟨by decide, ?_⟩
    have check := good.2
    rw [hd] at check
    have taken : raw.val.take 64 = raw.val := List.take_of_length_le (by simp)
    simpa [Verified, Meaning.key, Meaning.path, tap, hb, List.setSlice!, Array.val_to_slice, taken]
      using check
  rename_i legacy
  have pk' : (Meaning.key req.key).publicKey = bytes req.key.public_key.val := by
    simp [Meaning.key, originKey, legacy]
  obtain ⟨r, made, _⟩ := comes_back (laws.sign sk.secret digest)
  simp only [core_rs.derive.PrivateKey.sign, made, Std.bind_ok]
  rcases r with _ | raw
  · question_mark
  question_mark
  obtain ⟨accepted, asked, checked⟩ := comes_back (laws.verify req.key.public_key digest raw)
  simp only [asked, Std.bind_ok]
  cases accepted
  · simp
  · simp only [ite_true]
    step with Der.encode_spec raw as ⟨s, der, _, bound⟩
    refine ⟨bound, ?_⟩
    unfold Verified
    have notTap : (Meaning.key req.key).path.taproot ≠ true := legacy
    simp only [notTap]
    refine ⟨_, _, _, asked, pk'.symm, hd, der, ?_⟩
    rw [pk', ← hd]
    exact checked rfl

/-- A successful run from a wallet to the checked signature. The same key fixes the
address, the challenge script and the digest. Every page was current on the way. -/
theorem reviewed_signature (laws : CurveLaws inst c) {master m path text}
    (is : Derive.IsMaster master m) {first last : MessageSession} {seen : List MessageSession}
    {button : core_rs.session.Key} {request : MessageRequest} {encoded len}
    (opened : MessageSession.new inst c master path text = ok (Ok first))
    (walk : Meaning.Shared.Walk advances first last seen)
    (approved : MessageSession.press last button = ok (.Approved request))
    (signed : MessageRequest.sign inst request c = ok (Ok (encoded, len))) :
    Ready first master m path text ∧ button = .Approve ∧
    last.position.val + 1 = first.count.val ∧
    (∀ i < first.count.val, ∃ s ∈ seen, s.request = first.request ∧ s.address = first.address ∧
      s.count = first.count ∧ s.position.val = i ∧ ∃ p, MessageSession.page s = ok p ∧ Shows s p) ∧
    len.val ≤ 72 ∧ Verified inst c (Meaning.key first.request.key)
      (bytes text.val) (bytes (encoded.val.take len.val)) := by
  obtain ⟨_, e, ready⟩ := comes_back (start laws master m is path text)
  obtain rfl := Result.ok_injective (e.symm.trans opened)
  obtain ⟨yes, same, final, all⟩ := history ready walk approved
  rw [same] at signed
  refine ⟨ready, yes, final, all, ?_⟩
  obtain ⟨_, returned, checked⟩ := comes_back (sign laws first.request m
    (by rw [ready.same]; exact is) ready.own)
  obtain rfl := Result.ok_injective (returned.symm.trans signed)
  rw [← ready.text_eq]
  exact checked

end Proofs.Message
