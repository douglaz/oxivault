import OxivaultSigner.Generated.Review
import OxivaultSigner.Meaning.Signing
import OxivaultSigner.Proofs.Taproot

/-! # BIP-340 signing and the independent check -/

open Aeneas Aeneas.Std Result
open Meaning (CurveLaws number)

namespace Proofs.Signing

open Spec.Taproot (script outputKey tweakSecret)

/-- The signer was given the BIP-86 tweaked secret. The verifier accepted
the signature for the output key from the spent script. No correctness of
the signing algorithm is assumed. -/
theorem checked_schnorr_spec {C : Type} {inst : core_rs.curve.Curve C} {c : C}
    (laws : CurveLaws inst c) (secret : Array U8 32#usize) (spk : Array U8 34#usize)
    (digest : Array U8 32#usize) (owns : script (number secret) = some (Meaning.bytes spk.val)) :
    core_rs.signing.checked_schnorr inst c secret spk digest ⦃ r =>
      match r with
      | .Ok raw => (∃ tweaked, tweakSecret (number secret) = some (number tweaked) ∧
          inst.sign_schnorr c tweaked digest = ok (some raw)) ∧
          Meaning.TapChecked inst c ((Meaning.bytes spk.val).drop 2)
            (Meaning.bytes digest.val) (Meaning.bytes raw.val)
      | .Err _ => Meaning.SchnorrFails inst c ⦄ := by
  unfold core_rs.signing.checked_schnorr
  step with Taproot.tweak_secret_spec laws secret as ⟨ key, hk ⟩
  rw [script, outputKey, ← hk] at owns
  rcases key with - | sk
  · simp at owns
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at owns
  cases pub : Spec.Secp256k1.publicKey (number sk) with
  | none => simp [pub] at owns
  | some Q =>
    simp [pub] at owns
    have x : (Meaning.bytes spk.val).drop 2 = Q.drop 1 := by rw [← owns]; simp
    obtain ⟨ made, signed, - ⟩ := comes_back (laws.sign_schnorr sk digest)
    simp only [signed, Std.bind_ok]
    rcases made with - | raw
    · simp only [WP.spec_ok]
      exact ⟨sk, digest, Q, pub, .inl signed⟩
    step as ⟨ pk, hpk ⟩
    have bytes : Meaning.bytes pk.val = (Meaning.bytes spk.val).drop 2 := by
      simp [hpk, Meaning.bytes]
    obtain ⟨ accepted, asked, verified ⟩ := comes_back (laws.verify_schnorr pk digest raw)
    simp only [asked, Std.bind_ok]
    cases accepted
    · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨sk, digest, Q, pub, .inr ⟨ pk, raw, bytes.trans x, signed, asked ⟩⟩
    · simp only [ite_true, WP.spec_ok]
      refine ⟨ ⟨ sk, hk.symm, signed ⟩, ⟨ _, _, _, asked, bytes, rfl, rfl ⟩, ?_ ⟩
      rw [← bytes]
      exact verified rfl

end Proofs.Signing
