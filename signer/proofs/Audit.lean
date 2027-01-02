import OxivaultSigner
import Lean.Util.CollectAxioms

/-!
# Audit

`lake env lean Audit.lean` fails if anything in this package rests on an axiom outside the
allowed list, or declares one. Its output, the axioms behind each headline theorem, is compared
with `audit.expected`.
-/

open Lean Elab Command

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every declaration of this package, with the axioms it rests on. -/
def audit : CommandElabM Unit := do
  let env ← getEnv
  let mut checked := 0
  for (decl, info) in env.constants.map₁ do
    if let some index := env.getModuleIdxFor? decl then
      if (`OxivaultSigner).isPrefixOf env.header.moduleNames[index.toNat]! then
        if info matches .axiomInfo _ then throwError "axiom declared here: {decl}"
        for used in ← collectAxioms decl do
          unless allowed.contains used do throwError "{decl} rests on {used}"
        checked := checked + 1
  if checked < 100 then throwError "the audit saw only {checked} declarations"

#eval audit

#print axioms Theorems.g1_tagged_hash
#print axioms Theorems.g1_tweak
#print axioms Theorems.g1_script
#print axioms Theorems.message_digest
#print axioms Proofs.Message.generic_field
#print axioms Proofs.Message.start
#print axioms Proofs.Message.page
#print axioms Proofs.Message.recover
#print axioms Proofs.Message.different
#print axioms Proofs.Message.history
#print axioms Proofs.Message.sign
#print axioms Proofs.Message.reviewed_signature
#print axioms Theorems.z1_worth
#print axioms Theorems.z1_no_proof
#print axioms Theorems.z1_other_coin
#print axioms Theorems.Shared.z1_worth
#print axioms Theorems.Shared.z1_no_proof

#print axioms Theorems.h1_sha256
#print axioms Theorems.h1_ripemd160
#print axioms Theorems.h1_hash256
#print axioms Theorems.h1_hash160
#print axioms Theorems.h2_sha512
#print axioms Theorems.h2_hmac_sha512
#print axioms Theorems.h2_pbkdf2
#print axioms Theorems.k1_seed
#print axioms Theorems.dice_d1_words
#print axioms Theorems.dice_d2_seed
#print axioms Theorems.dice_d3_quality
#print axioms Theorems.q1_read
#print axioms Theorems.q1_one_meaning
#print axioms Theorems.q2_drawn
#print axioms Theorems.k2_master
#print axioms Theorems.k3_same
#print axioms Theorems.k2_keys
#print axioms Theorems.curve_laws_can_hold
#print axioms Theorems.p1_returns
#print axioms Theorems.p1_exact
#print axioms Theorems.p1_complete
#print axioms Theorems.p1_one_meaning
#print axioms Theorems.a1_address
#print axioms Theorems.a1_one_address
#print axioms Theorems.r1_receiving_address
#print axioms Theorems.r2_own_output
#print axioms Theorems.t1_private_keys
#print axioms Theorems.t1_account
#print axioms Theorems.t1_new
#print axioms Theorems.t1_review
#print axioms Theorems.t1_session
#print axioms Theorems.t1_request
#print axioms Theorems.t1_sign
#print axioms Theorems.t1_joiner
#print axioms Theorems.t1_lend
#print axioms Theorems.t1_splitter
#print axioms Theorems.t1_derived
#print axioms Theorems.t3_review
#print axioms Theorems.t4_fee
#print axioms Theorems.g3_fee
#print axioms Theorems.o1_change
#print axioms Theorems.o1_no_false_claim
#print axioms Theorems.l1_change_is_near
#print axioms Theorems.t6_nothing_hidden
#print axioms Theorems.t7_rejected
#print axioms Theorems.t7_approved
#print axioms Theorems.g2_tap_digest
#print axioms Theorems.d1_digests
#print axioms Theorems.w1_signed_file
#print axioms Theorems.s1_checked_signatures
#print axioms Theorems.e1_end_to_end
#print axioms Theorems.e2_words_to_signed_file
#print axioms Theorems.x1_amount
#print axioms Theorems.x1_path
#print axioms Theorems.x1_different
#print axioms Theorems.x2_pages
#print axioms Theorems.x2_nothing_missing
#print axioms Theorems.x3_every_page
#print axioms Theorems.x3_cancel
#print axioms Theorems.x3_can_approve
#print axioms Theorems.x3_signed_file
#print axioms Theorems.b1_joined
#print axioms Theorems.b1_refused
#print axioms Theorems.b1_written
#print axioms Theorems.b1_round_trip
#print axioms Theorems.verifier_law_can_hold
#print axioms Theorems.u1_returns
#print axioms Theorems.u1_exact
#print axioms Theorems.u1_one_image
#print axioms Theorems.u2_stores
#print axioms Theorems.u2_layout
#print axioms Theorems.u3_install
#print axioms Theorems.u4_login
#print axioms Proofs.Shared.checksum_spec
#print axioms Proofs.Shared.extended_key_spec
#print axioms Proofs.Shared.session_of_descriptor
#print axioms Proofs.Shared.less_spec
#print axioms Proofs.Shared.insert_spec
#print axioms Proofs.Shared.sorted_eq
#print axioms Theorems.Shared.account_after_reader
#print axioms Theorems.Shared.s3_script_and_address
#print axioms Proofs.Shared.shared_path_spec
#print axioms Proofs.Shared.checked_key_sound
#print axioms Proofs.Shared.signature_room
#print axioms Proofs.Shared.checked_input_sound
#print axioms Proofs.Shared.list_history
#print axioms Proofs.Shared.payment_history
#print axioms Proofs.Shared.point_in_script
#print axioms Proofs.Shared.signed_input
#print axioms Proofs.Shared.fingerprint_spec
#print axioms Proofs.Shared.number_spec
#print axioms Proofs.Shared.origin_number_valid
#print axioms Proofs.Shared.account_number_spec
#print axioms Proofs.Shared.read_origin_sound
#print axioms Proofs.Shared.read_origin_complete
#print axioms Proofs.Shared.read_signer_sound
#print axioms Proofs.Shared.read_signer_complete
#print axioms Proofs.Shared.stored_display
#print axioms Proofs.Shared.entry_parsed
#print axioms Proofs.Shared.parsed_entry
#print axioms Proofs.Shared.list_sound
#print axioms Proofs.Shared.list_complete
#print axioms Proofs.Shared.represents_list
#print axioms Proofs.Shared.descriptor_spec
#print axioms Theorems.Shared.s1_descriptor
#print axioms Theorems.Shared.s2_session
#print axioms Proofs.Shared.signed_file
#print axioms Proofs.Shared.review_sound
#print axioms Theorems.Shared.s5_signed_file
#print axioms Theorems.Shared.s6_signed_after_approvals
#print axioms Theorems.Shared.s6_signed_after_registration
#print axioms Proofs.Shared.m7_approval_code
#print axioms Spec.Shared.same_approval_body
#print axioms Spec.Shared.approval_message_unique
#print axioms Proofs.Shared.wallet_fingerprint_spec
#print axioms Proofs.Shared.shared_accessors
#print axioms Proofs.Shared.descriptor_child
#print axioms Proofs.Shared.request_digest
#print axioms Proofs.Shared.review_complete
#print axioms Theorems.Shared.s4_review
#print axioms Proofs.Shared.sortedScript_binds
#print axioms Proofs.Shared.witnessScript_perm
#print axioms Proofs.Shared.payment_unique
#print axioms Proofs.Shared.reordered
#print axioms Theorems.Shared.pays_list
#print axioms Theorems.Shared.s7_shared_money
#print axioms Theorems.Shared.s8_order_of_rows
#print axioms Theorems.Shared.s8_order_of_signers
