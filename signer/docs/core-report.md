# Report on the signing core: from seed words to a signed file that was read, proven

**Verdict: Pass with limits.** The texts, the pages, the session, the warnings and the QR codes are in
the proven core. The screens for a Coldcard Q run on the desktop. The evidence and measurements
below describe the original P2WPKH run. The [Taproot report](taproot-report.md) covers both
account types and mixed payments. The limits:

- Sparrow's button *Show QR*, and all its files for an account that was imported *as a Coldcard*, leave
  out the previous transactions. That works only when all inputs are Taproot. An account imported
  as an *Output Descriptor* works, with files and with *File > Show PSBT as QR*.
- Sparrow's window got no camera. Two steps were not done in it: scanning the account's code, and scanning
  the signed codes. ZBar read both from the simulator's pictures, Sparrow's own decoder joined the signed
  codes, and the window loaded the result as a file.
- Nothing was run on a device.

## What was proven

Take any words, any passphrase and any file. If a session on this file gives a signing request and
signing gives a file, then the following hold.

- Every page of the review was the current one at least once since the file was loaded, and the last key
  was the approval. The pages hold each output with its exact amount and its full address or path, the
  totals, the fee computed from the reviewed amounts, the warnings, any effective lock height and the
  longest delay in blocks. Equal pages imply equal values for all of these. The pages do not list raw
  input sequences, nor which input asks for the delay.
- The file is one valid PSBT for one transaction. No input requests a relative delay in time. If any
  requests one in blocks, the largest number is shown, also in version 1, where the network ignores it.
  A zero lock time or a final sequence on every input gives no lock page. Otherwise the signer
  refuses a timestamp and shows any block height, even if that block has already been mined.
  The payment can be mined only after that block.
- Each reviewed spent output belongs to a key derived from these words at the stated path.
  If any input is P2WPKH, every input must supply its previous transaction. The signer checks
  its ID, output index and any repeated spent output. In an all-Taproot file the spent outputs
  alone suffice. Each DEFAULT signature commits to all their amounts and scripts. The file
  cannot establish whether the coins exist or remain unspent.
- The verifier has accepted one signature for each input, and the signed file is the same file with one
  signature more for each input.

A file that was split into QR codes is the same after joining, and parts with different headers are never
joined. **What this does not cover:** the drawing of the letters, the display itself, and whether the
user looked. For the QR codes: the picture, the scanning and the compression.

The curve library is still assumed to keep the laws in `Meaning/Curve.lean`. Outside the core a session
is the only way to a signing request. The compiler checks that, because Lean does not see Rust's privacy.

## Lock checks

The [regtest script](../scripts/regtest.py) checks a payment three blocks ahead with Bitcoin Core.
It checks refusal before that height and mining in the next block. A Taproot payment that asks for
two confirmations of its coin is shown and signed. Core refuses it with one confirmation and mines
the same signed file with two. A delay in time is refused in both versions, as is an effective time
lock. Two cases have no effective lock.

The [Sparrow script](../scripts/sparrow.py) makes Taproot payments until Sparrow has used both of its
ways against fee sniping, a lock height and a delay in blocks (BIP-326). Each page must be there exactly if
the file has that lock. An earlier version refused every relative delay, and with it about half
of Sparrow's Taproot payments.

Eleven deliberate faults remove a refusal, omit a page, or show another height, another delay or none.

## Receiving addresses

R1 covers the address text of the external branch at
`m/84'/1'/account'/0/index` or `m/86'/1'/account'/0/index`, under the curve laws.
The core refuses hardened account and address numbers. R2 connects that address to a review of
a payment with the same script and wallet claim. The review shows it as a payment to ourselves.

The device derives again for each new number. Only public text stays on the receiving page.
The derivation runs in a separate frame and the caller wipes the stack before handing the text
to the display. The text and the QR payload both come from that one address. The drawing,
scanning, timing and erasure tests are outside the Lean theorems.

The comparisons use the BIP-84 and BIP-86 examples where their mainnet paths allow, and derive
test-network addresses independently with rust-bitcoin, including index 2^31 − 1.
Bitcoin Core and Sparrow use `bcrt` on their private regtest chain. The comparison checks the
same witness programs as the signer's `tb` addresses, and tests the signer's complete address
strings against rust-bitcoin. ZBar and Sparrow's QR library read the exact `tb` text from the
receiving pictures.

The Q showed the next SegWit address in 155 ms and the next Taproot address in 210 ms. Both
Discovery panels took at most 250 ms. The receiving journeys used 31,528 bytes of stack on the
Q and 29,184 on Discovery. After leaving the receiving page, searches found only the wallet's
master key and chain code. After power loss the searches found no keys. The whole Cortex-M4
build has a static stack bound of 10,428 bytes for its checked call paths.

## Dice

The dice theorems cover the calculation, the refusals and accepting the resulting words with a
printable BIP-39 passphrase. The hash takes the ASCII digits in order. Twelve words use its first
16 bytes. Twenty-four words use all 32. The known six-throw example checks the calculation only.
The signer's ordinary entry refuses so few throws. Separate tests compare longer and seeded-random
lists with `sha2` and `bip39`. [Published dice-only example](https://coldcard.com/docs/verifying-dice-roll-math/#verify-dice-rolls-only)

A face is too frequent if it occurs in at least half of the throws for 12 words, or two fifths
for 24. The other check refuses an exact period of one through six throws, including a final
partial repetition. With independent fair throws, at count n and frequency threshold t, the union
bound for the frequency check is six times the binomial upper tail from t to n with probability
1/6 per face. The period check adds at most the sum of 6^(p − n) for p from 1 through 6.
Evaluating this bound for every supported count through 256 gives maxima of 3.45 × 10⁻⁷ for
12 words at 50 and 1.54 × 10⁻⁷ for 24 words at 100. Bad dice can pass both checks.

The screens keep the throws and words in buffers that are erased. They clear the picture, and their
callers overwrite the stack used for the calculation. The comparison CLI exposes the words on
standard output and is for throwaway rolls. Program and emulator journeys check confirmation,
memory erasure and timing.

## Seed words in a code

The core turns the digits or bytes of a code into words, and words into digits. The theorems Q1 and Q2 compare both with a
transcription of the SeedQR specification, and the words then go through the same function as typed ones, which checks their checksum.
The nine examples of the specification are a separate test. K3 is about the check of a backup: it says *the same* exactly if
both private keys and both chain codes are equal, whatever the fingerprints are. That the squares on the display are the
code of these digits is not proven. The journeys read them from the pixels, and ZBar reads the drawing.

## Original evidence

| | |
|---|---|
| Deliberate faults | 166 of 166 caught, 38 of them new: 162 by a failing proof, 4 by a check of the compiler. 44 of them pass the unit tests |
| Pictures | 13 stories told by key presses, each frame compared with a stored picture. The letters are read back from the pixels and equal the core's pages: 64 outputs, the longest addresses, 21,000,000 BTC |
| BBQr | 2,000 random files each way against the reference implementation, in `H`, `2` and `Z`, with parts shuffled and repeated. More than 2,500 mixed series are refused. ZBar reads both sizes of code from saved frames |
| Sparrow 2.5.7, private regtest chain, hidden display | Imports the account, shows the address that Bitcoin Core derives, receives, pays, takes the signed file back and broadcasts it. It saves PSBT version 0. The signer also reads version 2 |
| Bitcoin Core 32.1, private regtest chain | Mined payments signed by the command line, including files of version 2. Two dishonest amounts, a file of version 1, a missing yes and other words give no signed file |
| Other crates | Same answers as `bitcoin`, `bip39`, `miniscript` and `k256` on 120,000 random reviews with all their pages, about 6,000 signed files, 120,000 files, 2,000 key paths, and the official data of BIP 32, 39, 143, 174 and 380 |
| The curve laws | Hold for `libsecp256k1` and HACL\* on random and extreme numbers. 2,699 wrong signatures were refused |
| Second check | Lean's separate checker replays every module |

## Secrets

| Secret | Where it lives | Wiped |
|---|---|---|
| Words, passphrase | One buffer each. The simulator also draws them, and clears the frame. The command line keeps them out of the buffer of standard input, and a terminal does not show them | When the wallet is made |
| Seed | The stack of the core | With the stack, by overwriting 128 KB below the caller |
| Master key | One place, until the words are forgotten or the program ends | Then |
| Keys of the inputs | The stack of the core, once for the review and once to sign | With the stack |

The core wipes nothing: it has no unsafe code, and the caller owns its memory. The compiler may leave
copies in registers and in the frame of the calling function. The gate therefore searches the memory of
the command line while it waits for the yes: it finds no copy of the words or the seed, and the master key
once, where it is needed. That says something about this one build, and nothing about the simulator, whose
window belongs to the desktop. In the hashes for keys, no branch and no memory index depends on a secret
(x86-64 build). These measurements concern the command line. The firmware can also blind curve operations.

## What is trusted

Charon, Aeneas and its models of Rust's standard library, Lean's kernel, `rustc`, and for signatures the
C compiler and the curve laws. A person must read the specification, `Meaning/` and the statements in
`Theorems.lean`, about 3,000 lines without the word list. The screens are trusted to show the page that the
session gives them, and to pass on the keys. Two small crates are used there: `miniz_oxide` unpacks, and
`qrcodegen-no-heap` draws. A wrong result of the first is a file like any other, and is reviewed.

## Original size and time

| Lines | |
|---|---|
| Rust core | 3,646, and 782 for the word list |
| Screens, simulator, command line, curve, device | 1,558, 529, 280, 74, 135 |
| Rust tests | 4,225: 1,362 unit, 173 privacy, 805 screens and simulator, 1,885 comparison. And 1,047 of Python and Java around Bitcoin Core, Sparrow and BBQr |
| Specification and meaning | 1,968, with 267 for the word list |
| Theorems, with their short proofs | 1,277 |
| Proofs | 14,690, about 4 for each line of the core |
| Examples and test vectors in Lean | 749 |

The quick gate takes 15 to 45 seconds warm. The full gate takes about 40 minutes on a busy machine with 8
cores, most of it for the faults.

| Target | Code | Constants | Largest frame | Bound for the stack |
|---|---|---|---|---|
| `thumbv7em-none-eabihf` (Coldcard) | 22.3 KB | 21.4 KB | 1,824 bytes | 19.1 KB |
| `riscv64gc-unknown-none-elf` (Krux) | 29.1 KB | 23.1 KB | 2,032 bytes | 22.0 KB |
| `arm-unknown-linux-gnueabihf` (SeedSigner) | 34.2 KB | 21.4 KB | 1,816 bytes | 19.0 KB |
| `xtensa-esp32s3-none-elf` (ESP32-S3) | 30.9 KB | 22.2 KB | 2,064 bytes | 23.7 KB, limit 24 |
| `x86_64-unknown-linux-gnu` | 30.4 KB | 22.8 KB | 1,976 bytes | 20.9 KB |

That is the core with the calls of firmware, without a curve library. The bound adds up all frames, but
counts the QR codes and the rest apart, because neither calls the other.

The whole signer for Cortex-M4, with screens, QR codes, `libsecp256k1` and HACL\*, has 185 KB of code and
constants. On its deepest path it needs 11.7 KB of stack, and 8.2 KB outside the curve library. No frame
there is above 2.1 KB. Beside the stack it borrows 19 KB for the frame, 262 KB to join QR codes, 10 KB to
unpack, and room for two files.

The [fee argument](taproot-report.md#digests-and-fee) explains why mixed payments need every
previous transaction. The [Q](../REPORT.md) and [Specter board](specter-board.md) reports give
the firmware measurements.
