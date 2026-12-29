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
The other signatures travel through untouched and unchecked: the signer does not
say whether they are valid or how many are missing. Use the coordinating wallet to
combine, finalize, and broadcast on the test chain.

## Proofs and evidence

The [public statements](../proofs/OxivaultSigner/Theorems.lean) use one
[interpretation of a descriptor](../proofs/OxivaultSigner/Meaning/Shared.lean).
The [specification](../proofs/OxivaultSigner/Spec/Shared.lean) gives a unique
meaning to a decoded descriptor and proves its bounds and origin checks.

* **S1 and S2.** Every input slice returns a result. The Rust reader accepts
  exactly the lists in the grammar, including the BIP-380 checksum, Base58Check
  key, origin metadata, point validation and distinctness. A session opens
  exactly when one fingerprint matches and the stated BIP-48 account derives
  the same public point and chain code. The stored entries preserve the text
  used for display.
* **S3.** For a bound wallet, `s3_script_and_address` covers both branches,
  every index, duplicate rejection, sorting the derived points, the exact
  script bytes, the witness program and the receiving address.
* **S4.** Given a bound wallet and one key slot per input and output,
  parsing and review accept exactly the specified shared payments. A
  successful review shows every destination, both subtotals, fee and locks.
  The signer checks the previous transaction and witness script of every
  input, and derives each claimed path. A failed branch derivation matters
  only when the payment uses that branch.
* **S5.** The signing loop signs each reviewed input's BIP-143 digest with
  the private child of the master and verifies it against a point in the
  sorted script. On success the writer adds exactly these signatures to the
  original PSBT and preserves the remaining fields.
* **S6.** `s6_signed_after_approvals` joins the words, list text, review and
  signing calls. Both approvals were on the last page, and every page before
  it was current. For the list the proof covers the data of each page: the
  threshold, and the number, fingerprint, path and key of each signer. The
  command line writes the text around them, which is not proven. For the
  payment it covers the exact title and rows, with the shared-wallet notice,
  paths, addresses, totals and locks. It cannot establish that a person read
  them.

The [proof guide](proofs.md) describes the curve, toolchain and transaction
identifier assumptions. The shared proofs also use the public tweak law,
including failure on invalid points. They do not assume agreement between
private and public derivation. Compare an authentic copy of the list before
approving it. Shared screens and registration belong to the next milestone.
