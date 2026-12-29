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

The specification defines the descriptor, BIP-32 child keys, witness script,
review, script code, and partial-signature fields. The descriptor grammar decodes
at most one list and establishes its bounds, origin metadata, and valid points.
The code proofs cover unique fingerprint selection, duplicate-key checking,
public child derivation, BIP-48 account derivation, the version-zero witness
program, previous-transaction funding, and the BIP-143 digest of the witness
script in the input map. Both approval transitions require the last page and
the approval key. The signature proof binds the private child to the reviewed
public key and checks the result. The input writer preserves the original fields
and appends one signature field. [Specification](../proofs/OxivaultSigner/Spec/Shared.lean)
and [proofs](../proofs/OxivaultSigner/Proofs/Shared.lean)

The key proofs assume the curve interface laws, including the public tweak law
for valid and invalid compressed points. The test suite compares the public tweak
with RustCrypto and address and script derivation with Miniscript. Bitcoin Core
combines, finalizes, and mines payments for two of two, two of three, and three
of five signers. Payment authorization depends on the user comparing an
authentic copy of the list.
The existing signer proof guide covers the curve, toolchain, and transaction
identifier assumptions. [Proof guide](proofs.md)

Open proof obligations include full descriptor equivalence, binding the entire
accepted list to the seed, witness-key sorting, full payment review, and a joined
proof from every approval page through writing the complete signed file. The
shared-wallet screens and registration file belong to the next milestone.
