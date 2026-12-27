# Single-key Taproot

**Core checks.** The signer accepts single-key Taproot and P2WPKH inputs
together. Device and wallet results are separate from the core proofs.

## From a private key to a script

[Spec/Taproot.lean](../proofs/OxivaultSigner/Spec/Taproot.lean) follows the private
derivation in [BIP-341](https://github.com/bitcoin/bips/blob/master/bip-0341.mediawiki#computing-the-output-script).
For a valid private key d, derive the compressed point. If its prefix is 03, use n − d
to represent the same x with even y. Hash x alone under the TapTweak tag. An absent
tree contributes zero bytes. Reject a tweak at least n or a zero sum modulo n.
Take the public key of the sum and serialize its x coordinate after OP_1 and 0x20.

The three G1 statements in [Theorems.lean](../proofs/OxivaultSigner/Theorems.lean)
cover every tag and message, and every 32-byte candidate secret, including refusals.
They compare the translated code with that private derivation. The equivalence to
adding the tweak point to the even public point is tested against public derivation.
There is no separate proof of the group identity. The additional curve law says that
negation of a valid d returns n − d. The construction in
[Proofs/Laws.lean](../proofs/OxivaultSigner/Proofs/Laws.lean) satisfies all the laws.

[The comparisons](../compare/tests/taproot.rs) cover all three BIP-86 scripts,
the no-tree BIP-341 wallet example and 500 random test-network scripts and
addresses. Each random key and its negative must agree. The branch check exercises
both public parities with the remaining bytes marked secret, using stand-ins at
the curve boundary. It says nothing about timing inside the curve library.

## Paths and change

The key API derives both test-network purposes. A wallet claim uses BIP-174
for 84 or [BIP-371](https://github.com/bitcoin/bips/blob/master/bip-0371.mediawiki#specification)
for 86. There can be at most one such claim per map across both field types.
The x-only origin and internal key must agree with the derived key, and the
output script must match the private tweak. All maps exclude nonzero leaf
counts and tree fields, including those on foreign outputs. An unclaimed
output is shown at its address. The account page exports either
a BIP-84 wpkh descriptor or a BIP-86 tr descriptor. For 200 accounts,
Miniscript checks both checksums and the scripts on both branches.

The change rule uses both
the purpose and the account number. If either differs among the inputs, no output
qualifies as change. Both path texts include the purpose and have the same size
bound. K2 covers derivation at both purposes, and X1 distinguishes their texts.
The change calculation is checked for arbitrary lists of paths. L1 applies to
accepted files of either kind and to mixed payments.

## Digests and fee

G2 checks BIP-143 ALL and BIP-341 DEFAULT against
[the digest definitions](../proofs/OxivaultSigner/Spec/Digest.lean).
An explicit type must agree and take exactly four bytes. The default key
path has no annex. Review hashes the amounts and length-prefixed scripts in
input order, once. The spending example uses input 4 of the official
BIP-341 wallet vector with its two precomputed hashes.

G3 gives one rule for the whole payment. If even one signature could be
BIP-143, every input needs its previous transaction. Check the ID without
witness, the output index and any repeated spent output. Otherwise a
computer could understate a different input each time and keep only the
signature made with the correct amount. A mixed file has to be safe even
if it discards all the Taproot signatures.

Only an all-Taproot file can rely on standalone outputs. Each DEFAULT
signature commits to the full ordered lists of amounts and scripts. A
wrong one makes every signature from that review unusable on the real
spend.

Consider each signature actually used, whatever the source of the other
witnesses. Both kinds bind every outpoint and output. In the first case
the outpoints fix every amount. In the second the signature binds them
directly. Even if the claims about input kinds differ between approvals,
the fee must match each contributing review. This reasoning assumes
binding identifiers, hashes and signatures and correct consensus checks.
The proofs establish the checked data and digest bytes. They cannot tell
whether the coins exist or remain unspent.

## Signatures

The curve trait now asks libsecp256k1 for BIP-340 signatures with zero
auxiliary bytes. The signer checks each against the output key from the
spent script. [Verification](../curve/src/schnorr.c) uses the unchanged
HACL* operations for lifting the even point and computing sG − eP.
A loop over the public challenge uses double and add to avoid a large
table on the stack. It
accepts only finite R with even y and the exact canonical x. The small
C layer, its interface and its composition with the challenge hash are
outside the HACL* proof. The laws require termination and soundness of
acceptance. The signer can return arbitrary bytes or fail.

All 19 official BIP-340 vectors exercise the C check, including the four
messages outside the 32-byte signing interface. Removing the even-y
check fails vector 6. Random comparisons exercise both libraries on 500
signatures and 500 altered cases. These checks do not establish the laws
for the libraries.

## Signed file

G4 carries S1, W1 and the end-to-end statements through both branches.
BIP-371 adds one field with key `13` in hex and the unmodified 64-byte
signature. BIP-174 adds the compressed key and the DER signature with
its ALL byte. Both reject duplicate keys. A comparison of 150 random
payments with 418 inputs checks the individual digests and every byte of
the signed files against the Bitcoin library, including mixed payments.

## Wallets

Bitcoin Core mined one and three Taproot inputs and a mixed payment
using the exported descriptors. The fee and the payment address matched
the pages. In two further reviews, a different input was understated by
100 satoshis each time. Only signatures for inputs with correct individual
amounts were kept. Core refused to finalize that combination and rejected
the raw transaction with a Schnorr signature error.

## Stack

The cross-target check follows relocations between compiled functions, including
the literal pools on Xtensa. It counts tail calls as nested calls, charges the
page callback to the signing entry, and rejects recursion or missing frames.
The 4 KiB frame limit and 24 KiB path limit are unchanged. The counts exclude
external curve calls, compiler helpers and the caller's own display code. The
whole-program Cortex-M4 check remains separate.
