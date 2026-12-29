import OxivaultSigner.Generated.Descriptor
import OxivaultSigner.Proofs.Derive
import OxivaultSigner.Proofs.Equal
import OxivaultSigner.Spec.Shared

/-! # Shared wallet descriptor keys -/

open Aeneas Aeneas.Std Result
open core.result.Result (Ok Err)
open core_rs
open Spec
open Meaning (CurveLaws number)

namespace Proofs.Shared

def publicChild (key : descriptor.ExtendedPublicKey) : Spec.Shared.PublicChild :=
  ⟨Meaning.bytes key.point.val, Meaning.bytes key.chain.val⟩

@[step]
theorem public_child_spec {C : Type} {inst : curve.Curve C} {c : C}
    (laws : CurveLaws inst c) (key : descriptor.ExtendedPublicKey) (i : U32) :
    descriptor.ExtendedPublicKey.child inst key c i ⦃ answer =>
      match answer with
      | Ok child => Spec.Shared.ckdPub (publicChild key) i.val = some (publicChild child)
      | Err _ => Spec.Shared.ckdPub (publicChild key) i.val = none ⦄ := by
  unfold descriptor.ExtendedPublicKey.child
  simp only [derive.HARDENED]
  split
  · rename_i hardened
    have hi : 2 ^ 31 ≤ i.val := by simpa using hardened
    simp only [Spec.Shared.ckdPub, hi, if_true, WP.spec_ok]
  · rename_i normal
    have hi : ¬ 2 ^ 31 ≤ i.val := by simpa using normal
    simp only [lift, Std.bind_ok]
    step as ⟨ h0, k0 ⟩
    step with hmac_update_spec h0 _ _ _ k0 as ⟨ h1, k1 ⟩
    step with hmac_update_spec h1 _ _ _ k1 as ⟨ h2, k2 ⟩
    step with hmac_finish_spec h2 _ _ k2 as ⟨ I, hI ⟩
    step as ⟨ left, right, h_left, h_right ⟩
    step with laws.tweak_public key.point left as ⟨ result, same ⟩
    simp only [Array.val_to_slice, Derive.be_u32, List.nil_append] at hI
    rw [hI] at h_left h_right
    simp only [number, h_left] at same
    simp only [Spec.Shared.ckdPub, hi, if_false, publicChild, WP.spec_ok]
    rw [← same]
    cases result <;> simp [h_right]

private def Different (point : Array U8 33#usize) (keys : List descriptor.DescriptorSigner) :
    core.result.Result Unit refusal.Refusal → Prop
  | Ok _ => ∀ signer ∈ keys, Meaning.bytes signer.key.point.val ≠ Meaning.bytes point.val
  | Err _ => ∃ signer ∈ keys, Meaning.bytes signer.key.point.val = Meaning.bytes point.val

private theorem distinct_loop_spec (iter : core.slice.iter.Iter descriptor.DescriptorSigner)
    (point : Array U8 33#usize) :
    descriptor.distinct_from_loop iter point ⦃ r =>
      Different point (iter.slice.val.drop iter.i) r ⦄ := by
  unfold descriptor.distinct_from_loop
  step as ⟨ o, iter', h ⟩
  rcases h with ⟨ more, rfl, h1, h2 ⟩ | ⟨ done, rfl ⟩
  · rw [List.drop_eq_getElem_cons more]
    step as ⟨ b, equal ⟩
    split
    · rename_i yes
      simp only [WP.spec_ok, Different]
      exact ⟨ _, List.mem_cons_self, equal.mp yes ⟩
    · rename_i no
      apply WP.spec_mono (distinct_loop_spec iter' point)
      rw [h1, h2]
      rintro (_ | _) h
      · intro signer mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact fun same => no (equal.mpr same)
        · exact h signer mem
      · obtain ⟨ signer, mem, same ⟩ := h
        exact ⟨ signer, List.mem_cons_of_mem _ mem, same ⟩
  · simp [Different, List.drop_eq_nil_of_le (show iter.slice.val.length ≤ iter.i by omega)]
termination_by iter.slice.val.length - iter.i
decreasing_by simp_all; omega

@[step]
theorem distinct_from_spec (keys : Slice descriptor.DescriptorSigner) (point : Array U8 33#usize) :
    descriptor.distinct_from keys point ⦃ r =>
      match r with
      | Ok _ => ∀ signer ∈ keys.val, Meaning.bytes signer.key.point.val ≠ Meaning.bytes point.val
      | Err _ => ∃ signer ∈ keys.val, Meaning.bytes signer.key.point.val = Meaning.bytes point.val ⦄ := by
  unfold descriptor.distinct_from
  step as ⟨ iter, h1, h2 ⟩
  simpa [h1, h2, Different] using distinct_loop_spec iter point

end Proofs.Shared
