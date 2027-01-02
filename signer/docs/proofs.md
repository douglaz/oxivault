# Proofs of the signing core

## BIP-322 simple

[The message specification](../proofs/OxivaultSigner/Spec/Message.lean) constructs both
virtual transactions. [The digest theorem](../proofs/OxivaultSigner/Proofs/Message.lean)
covers every byte string and both kinds of single key. It proves the transaction ID and
the signature digest with explicit ALL, including for Taproot.

The input spends output zero of a version-zero transaction with one null outpoint.
Its scriptSig commits to the message. Its only output pays zero to the address.
`Spec.Message.funding` shows that different funding bytes for the same outpoint would
give a double SHA-256 collision. We assume nobody can produce such a collision or a
second transaction with the same signing digest, or forge a signature. The proof
makes no assumption of injectivity for a hash.

[The message session](../proofs/OxivaultSigner/Proofs/MessageReview.lean) has a separate
approval type. `reviewed_signature` starts with the master key, path and message and follows
every key press to a checked signature. The address is the address of the derived key.
The first page is a notice, the second holds that address and path, then come up to four
pages of text, then the question. `history` covers every position. `recover` and
`different` show that the byte slices concatenate to the message and distinguish every
pair of messages. `press` and `cancel` account for early approval and cancellation.
The same curve laws as for payments apply.

The other direction holds too: **a payment is never such a proof**. The virtual transaction can come as
an ordinary payment, without the message in the file, and its signature would prove a text that no page
showed. It spends a coin of zero, and the review refuses every payment that spends one, for single-key and
shared wallets. `z1_worth` says so for every file that may be reviewed, `z1_no_proof` for the transaction
that BIP-322 signs with its own coin. A file can still claim another coin for that transaction.
`z1_other_coin` and its counterpart for shared wallets say what this takes. With a SegWit key it takes a
second transaction with the same ID, so a collision of the double SHA-256. With Taproot the signature
commits to the amount in the file. BIP-322 puts zero there, so its verifier sees another digest.

This rule makes the specification refuse more files than before. That weakens no claim: each theorem about
a payment that may be reviewed still holds for all of them, and the signer still accepts exactly the files
that the specification allows.

`generic_field` relates the field lookup to the parsed global map. The strict Sparrow
encoding checks, conversion from message slices to visible characters, and insertion
of the verified signature into the outgoing PSBT are outside these proofs.

## What is proven

The payment theorems apply to PSBT versions 0 and 2. In [the file specification](../proofs/OxivaultSigner/Spec/File.lean),
version 0 carries the unsigned transaction. Version 2 supplies its fields in the maps.
[BIP-370 lock selection](../proofs/OxivaultSigner/Spec/V2.lean) takes the greatest requirement of a
type all constrained inputs allow, preferring height when both work. Without requirements the
fallback applies, or zero when absent. Incompatible requirements fail. The same review rules
then check the transaction, including the restriction on time locks.

The signer accepts only fixed payments. In version 2 the two low bits of the optional
transaction flags must be clear. ALL and DEFAULT therefore leave the flags alone, including
the SINGLE bit and unknown bits. W1 applies without an exception.

The following results hold for every input that Rust allows on 32-bit and 64-bit machines.

| | |
|---|---|
| X3 | The headline. If a session gives a signing request, every page of this file's review was the current one at least once since the file was loaded, and the last key was the approval. Joined with E2: a signed file means that pages with exactly these texts were put up and approved. |
| X1, X2 | Each text is the specification's text of its value, and different amounts, paths, addresses and data have different texts. The pages hold every output with its amount and its full address or path, the totals, the fee, the warnings, any effective lock height and the longest delay in blocks. Nothing is cut off. Identical pages imply identical reviewed values, including the lock and that delay. |
| E2 | If one run from words and a file gives a signed file, then everything in E1 holds, each key is the BIP-32 key of these words at its path, and S1 and W1 hold. |
| E1 | All of the below but B1 together, for one run from words and a file to the digests. |
| S1, G4 | Before a byte of the signed file is written, the verifier has accepted one signature for each input, for its digest and the key that owns it. |
| W1 | The signed file is the approved file with one signature added to each input (DER plus ALL or 64-byte Schnorr), and nothing else is different. |
| H1, H2 | SHA-256, RIPEMD-160, SHA-512, HMAC and PBKDF2 equal their standards. |
| G1 | Tagged hashes agree with BIP-340. For any 32 bytes, the private tweak and script agree with BIP-341 and BIP-86 under the curve laws. |
| Dice D1 to D3 | Valid throws give the BIP-39 sentence of the specified SHA-256 bytes. The reading of words gives its BIP-39 seed. The dice checks can only refuse the list. |
| Q1, Q2 | The data of a QR code is accepted as words exactly if the SeedQR specification writes it for 12 or 24 words, and then gives exactly those words in their order. The code that is drawn for new words is their Standard SeedQR, and reading it gives the same words again. |
| K1, K2 | Words are accepted exactly if BIP-39 allows them, and give its seed. Each key is the one that BIP-32 derives at its path. |
| K3 | The check of a backup says "the same" exactly if both lead to one master key with its chain code. |
| P1 | A file is accepted exactly if it is a valid PSBT within the limits, and it has one meaning. |
| Shared S1 to S6 | [Shared wallets](shared-wallets.md) cover descriptor and account checks, sorted scripts, addresses, payment review and both approvals through the signed file. |
| Shared S7, S8 | A shared payment has one reading. Every spent amount comes from its previous transaction, the sums add up without a remainder, and change pays the script of the approved list and of no other. Neither the order of the signers nor the order of the inputs and outputs changes what is reviewed. |
| T1, T3 | Every single-key public function returns, without a panic, an overflow or an endless loop. A review comes back exactly when the specification allows one. |
| Z1 | Every coin that a reviewed payment spends is worth something, so no payment is a BIP-322 proof. |
| T4, T6, G3 | The fee is the sum of the reviewed spent amounts minus all outputs. See the fee rule below. Every output is shown, and the sums add up. |
| O1, L1 | Change pays the change branch of the purpose and account shared by all inputs, with an index below 100,000 and at most 100 above the highest input index. Our other outputs are shown with their paths. |
| A1 | The text shown for an output is the address of its script. |
| R1, R2 | A receiving address is the test-network address of the key at the requested external path. If a file pays that script and claims the path for that wallet, the review shows the output as our own. |
| T7, D1, G2 | Only approval gives a signing request. Each digest is BIP-143 ALL or BIP-341 DEFAULT for the approved transaction. |
| U1 to U3 | Installation requires a complete, verified image for this device signed by a known key, a successful PIN result and confirmation for that image. |
| U4 | The core requires a fresh PIN entry per login and a consent call for each of the last seven attempts. Fake-device tests check the prompts and that trial USB stops at seven. |
| B1 | Joining what the splitter wrote gives the same file. The joiner gives a file only when every part is there, and never mixes parts with different headers. |

Read the specification first: [`Spec/Review.lean`](../proofs/OxivaultSigner/Spec/Review.lean) says when
a file may be reviewed, [`Spec/Pages.lean`](../proofs/OxivaultSigner/Spec/Pages.lean) what the user reads,
and the files beside them transcribe the BIPs and standards. They mention no Rust. Then read
[`Proofs/Foundations.lean`](../proofs/OxivaultSigner/Proofs/Foundations.lean),
[`Theorems.lean`](../proofs/OxivaultSigner/Theorems.lean) and
[`UpdaterTheorems.lean`](../proofs/OxivaultSigner/UpdaterTheorems.lean), and the folder
[`Meaning/`](../proofs/OxivaultSigner/Meaning), which connects the two.

### When the fee is high

A warning appears when the fee exceeds 5% of the amount paid. It shows both numbers.
The amount paid is the sum sent to addresses of others. Only when there are no such outputs does it count payments to our own
addresses besides change. The *To others* total includes amounts lost to data, but the fee
comparison always excludes them.

### Why the fee needs the previous transactions

If even one input uses a `tb1q` key, the signer checks the previous
transaction for **every** input. That way the fee stays correct even if a
computer asks twice with different amounts and combines the signatures.
For a payment entirely from `tb1p` addresses, a single DEFAULT signature
covers every input amount and script. If any is wrong, that signature
cannot spend the real coins. The [fee argument](taproot-report.md#digests-and-fee)
explains the assumptions. The file alone cannot establish that a coin exists.

## What is not proven

- **What happens on the glass.** X3 says which text was current. It does not cover the drawing of the
  letters, the display itself, or whether the user looked. Tests read every page back from the pixels.
- **The hardware of the Q**: the crate `q/` with all the unsafe code, the boot program and the chip. The
  journeys run it against the vendor's own programs in an emulator.
- **Reading and writing the card's file system**, the crate `files/`. Its tests cut the power at every block.
- **The screens, the command line and the exported account.** They are tested, including the receiving
  address and its QR picture. That there is no way to
  a signature around the session is checked by the compiler, in [`only_way.rs`](../core/src/only_way.rs).
- **Writing a saved approval, and the key that this signer exports for a shared wallet**, the functions
  `save_approval` and `shared_public_key`. They are tested against files made without this code. What a
  device accepts later does not rest on them: `m7_approval_code` covers the code in the file, and shared S1 the list.
- **QR codes beyond their text**: the picture, the scanning, and the compression that BBQr allows. Two
  parts of different files with equal headers and sizes can be joined. The result must then still be a
  valid PSBT, and its own review must be approved.
- **The curve library.** The theorems on keys and signatures assume the laws in
  [`Meaning/Curve.lean`](../proofs/OxivaultSigner/Meaning/Curve.lean). Tests exercise those hypotheses.
  `libsecp256k1` signs. HACL\* checks ECDSA. A separate BIP-340 verifier uses HACL\* point
  operations. Its C code is outside the proof. No signing result is trusted before verification.
- That a transaction ID stands for one transaction, and which reason a refusal gives.
- Stack use, timing, wiping of memory, and anything the compiler does after the Rust source.
- That the translation is right. We trust Charon, Aeneas and its definitions of Rust's
  standard library, Lean's kernel, and `rustc`.
- Lean's libraries. Mathlib v4.37.1 and its dependencies come compiled from Mathlib's own cache.
  `setup.sh` takes them only if all files that Lean reads there give the digest in
  `proofs/libraries.sha256`, as they did when the proofs were made.

The proofs rest on Lean's three standard axioms and nothing else. The gate checks every declaration.
