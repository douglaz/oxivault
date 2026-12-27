# Single-key Taproot

**Verdict so far — fail for signing.** A Taproot address can be displayed as a recipient.
A Taproot input still fails review. The signer continues to sign only P2WPKH inputs.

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
output is shown at its address. Account export still selects 84.

The change rule uses both
the purpose and the account number. If either differs among the inputs, no output
qualifies as change. Both path texts include the purpose and have the same size
bound. K2 covers derivation at both purposes, and X1 distinguishes their texts.
The change calculation is checked for arbitrary lists of paths. L1 applies to
accepted files, which still have only BIP-84 inputs. No mixed file can yet be signed.

## Fee policy

Today every input needs a previous transaction. The signer checks the transaction ID
and output index and rejects a conflicting spent output. The fee is the sum of the
checked amounts less the outputs, assuming an ID identifies one transaction.

Keep that rule for the entire file if even one input needs a BIP-143 signature.
With two such coins a dishonest computer could otherwise understate a different coin
each time and keep only the signature for the correctly valued coin. Both signatures
could then spend the actual coins for a fee higher than either review showed.
A mixed file must be safe even if the computer discards the Taproot signatures.

Only a future all-Taproot review could use spent outputs alone. Each DEFAULT
key-path signature commits to every input amount and script as well as the
outpoints and outputs. A wrong value makes every signature from that review
unusable for the actual spend. Any usable signature would require a review with
the correct values. This assumes binding signature hashes and signatures and
does not establish the existence of the coins.

## Stack

The cross-target check follows relocations between compiled functions, including
the literal pools on Xtensa. It counts tail calls as nested calls, charges the
page callback to the signing entry, and rejects recursion or missing frames.
The 4 KiB frame limit and 24 KiB path limit are unchanged. The counts exclude
external curve calls, compiler helpers and the caller's own display code. The
whole-program Cortex-M4 check remains separate.
