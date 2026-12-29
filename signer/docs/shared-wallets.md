# Shared wallets on test networks

A shared wallet requires between two and five signers and at least two signatures.
Each signer needs a copy of the descriptor. The words of enough signers may still
be insufficient to find the coins without the full list and the threshold. Keep a
paper or other independent copy of the descriptor with each wallet backup.

## Compare and sign

Use a checksummed `wsh(sortedmulti(...))` descriptor. Give every signer a
fingerprint and origin, a test-network `tpub`, and `/<0;1>/*`. This device's
origin must be `m/48'/1'/account'/2'`. Use disposable test words and a test chain.

```sh
oxivault-signer shared-address WALLET 0
oxivault-signer sign --shared WALLET IN.psbt OUT.psbt
```

The command line asks for the seed words and passphrase. At every start it shows
the threshold, each signer's fingerprint and path, and the complete extended
public key. Compare the list with an independent copy before approving it.
**Compare receiving address zero on every signer before the first deposit.**
When every signer is required, losing any one of them loses the ability to spend.
The CLI prints `tb` addresses. On regtest, compare the witness program with
Bitcoin Core, which uses `bcrt` addresses.

A shared payment needs a version-zero PSBT with every previous transaction and
every input's witness script. The review derives each claimed address from the
approved list and checks the actual output script. A false claim for this device
refuses the file. Change stays within the approved wallet and the ordinary
change-index limits. The signer checks and adds its own signature to each input.
The other signatures travel through untouched. Use the coordinating wallet to
combine, finalize, and broadcast on the test chain.

## Proofs and evidence

The [public statements](../proofs/OxivaultSigner/Theorems.lean) use one
[interpretation of a descriptor](../proofs/OxivaultSigner/Meaning/Shared.lean).
The [specification](../proofs/OxivaultSigner/Spec/Shared.lean) gives a unique
meaning to a decoded descriptor and proves its bounds and origin checks.

* **S1 and S2.** Lean checks the BIP-380 checksum, Base58Check extended key,
  hexadecimal fingerprint, decimal reader and BIP-48 account selection on
  grammatical origins. Given a represented descriptor, the session checks
  exactly one matching fingerprint and compares the account point and chain
  code. The proof that the complete Rust descriptor reader implements the
  grammar remains open. The session theorem still depends on that result.
* **S3.** For a bound wallet, `s3_script_and_address` covers both branches,
  every index, duplicate rejection, sorting the derived points, the exact
  script bytes, the witness program and the receiving address.
* **S4.** Given the wallet's cached branches, each successfully checked input
  binds the previous transaction, witness script, path and public child.
  The full review equivalence, output classification and totals remain open.
* **S5 and S6.** The list history covers all pages of a represented list.
  Approval of a payment requires visiting every position with the same review.
  For a reviewed input and its derived private branches, the signature proof
  checks the signing call, digest and verification against a point pushed in
  that script. The writer proof covers one input map. Payment page contents
  and the complete signed file still need an end-to-end proof.

The [proof guide](proofs.md) describes the curve, toolchain and transaction
identifier assumptions. The shared proofs also use the public tweak law,
including failure on invalid points. They do not assume agreement between
private and public derivation. Compare an authentic copy of the list before
approving it. Shared screens and registration belong to the next milestone.
