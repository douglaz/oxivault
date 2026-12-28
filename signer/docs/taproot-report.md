# Single-key Taproot

**Pass with limits for test coins.** A single payment can use both single-key
Taproot and P2WPKH. The proof stops at the curve interface and the text
and bytes of the review and result. Devices were emulated. No hardware
or mainnet funds were used.

## Ownership and change

G1 in [Theorems.lean](../proofs/OxivaultSigner/Theorems.lean) covers all
tags, messages and 32-byte candidate secrets, including refusals.
[The specification](../proofs/OxivaultSigner/Spec/Taproot.lean) follows
BIP-341 private derivation. Negate an odd-y key, hash x alone under
TapTweak, add the tweak and use the resulting public x after OP_1 and
0x20. The negation law requires n − d for valid d.
[Proofs/Laws.lean](../proofs/OxivaultSigner/Proofs/Laws.lean) satisfies
all curve hypotheses. Equivalence with public point addition is tested
on the three BIP-86 scripts, the BIP-341 no-tree example and 500
random scripts and addresses, without a separate group identity proof.

At most one wallet claim per map may use BIP-174 or BIP-371. For
purpose 86, the x-only origin and internal key must match the derived
key and the script must match its tweak. Reject nonzero leaf counts
and tree fields even on foreign outputs. Show unclaimed outputs by
address. K2 and X1 cover both purposes and their path texts. Under L1,
any difference in input purpose or account number prevents change.
The change index must be below 100,000 and at most 100 above the
highest input index. Even an input at a distant index cannot lift the
first limit. Other claimed wallet outputs show the address and path
with a warning that they are not change.
Miniscript checks both exported descriptors and both branches for
200 accounts.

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

## Signatures and signed files

G4 extends S1, W1, E1, E2 and X3 to both kinds. Signing may return
arbitrary bytes or fail. The new laws require termination and sound
verification. Before writing, check every signature against the spent
key and digest. Add only BIP-371 field 0x13 with 64 bytes for DEFAULT
or BIP-174's partial signature with DER and ALL. Comparisons with
rust-bitcoin cover digests and whole files for 150 random payments
with 418 inputs, including mixed payments.

libsecp256k1 signs with zero auxiliary bytes. The independent
[verifier](../curve/src/schnorr.c) uses HACL* points, doubling and
adding over the public challenge to compute sG − eP. Require a finite
result with even y and canonical x equal to r. The C glue and challenge
composition are outside the HACL* proof. Tests cover all 19 official
BIP-340 vectors, 500 random signatures and 500 altered cases. Removing
the parity check fails vector 6. Valgrind exercises signing under both
parities with secret scalars and stand-ins at the curve boundary. It
cannot establish timing properties of either library.

## Wallets

Bitcoin Core mined one and three Taproot inputs and a mixed payment
using the exported descriptors. The fee and the payment address matched
the pages. In two further reviews, a different input was understated by
100 satoshis each time. Only signatures for inputs with correct individual
amounts were kept. Core refused to finalize that combination and rejected
the raw transaction with a Schnorr signature error.

Sparrow 2.5.7 imported both accounts and broadcast two payments per
account, by file and by QR. Core agreed on addresses and mined all four.
Its short QR omits previous transactions. That worked for Taproot.
For P2WPKH the signer refused it and accepted the full export. ZBar
read the screens. Sparrow's decoder handled the return codes without
a camera and the window loaded the decoded file.

## Device evidence and limits

Each device journey compares seven card and QR payments with the
CLI before mining and checks 21 refusals including trees, wrong keys,
unsafe hash types and missing transactions. The Taproot change added account export pictures.
Payment pages already rendered version 1 addresses.
A mixed payment shows the wallet's output with its path.

A memory check on Discovery initially found a tweaked key after signing.
Keeping signing in a separate stack frame lets the caller wipe it.
The searches include the tweaks, tweaked private keys and derivation
keys. They sample memory at selected points and cannot prove erasure.

| Inputs | Q signing time | Q million cycles | Q longest feed gap | Discovery million instructions |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 400 ms | 47 | 215 ms | 29 |
| 20 | 5,225 ms | 626 | 231 ms | 346 |
| 64 | 17,515 ms | 2,101 | 426 ms | 1,161 |

These are emulator measurements. Discovery's longest feed gap was 444 ms.
The stack high-water marks including wiping were 32,328 bytes on the Q
and 30,360 on Discovery at all three sizes, within their 64 KiB stacks.
Static analysis of the linked Cortex-M4 signer gives 10,388 bytes.
The existing HACL* ECDSA frame uses 5,688 bytes of its 5,700-byte
allowance. No new frame exceeds 4 KiB.

The ESP32-S3 core uses 5,232 of 24,576 bytes on its deepest compiled
path. The check follows relocations including Xtensa literal pools, counts
tail calls as nested calls and charges the page callback to the signing
entry. It excludes external curve calls, compiler helpers and display code.

The Taproot work added 44 deliberate faults to the 196 existing ones, plus the C parity
check above. The [checks](checks.md) distinguish a failed proof from a
failure to compile or translate.
