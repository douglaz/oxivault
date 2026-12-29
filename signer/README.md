# Proven signing core

What a Bitcoin signer does from seed words and a PSBT file to a signed file, written in plain Rust and
proven in Lean 4. It derives the keys, checks the file, leads the user through the outputs, totals, fee
and any effective lock height, and signs once the user approves the last page. The proofs are about the Rust itself:
[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate it to Lean, and the theorems speak
about the translation. The same code compiles for five kinds of device.

Around it is firmware for a Coldcard Q, with an updater that can bring back the official one, and for the
STM32F469I-DISCO, the board of Specter DIY, which is used by touch. The screens of the Q run in a simulator on
the desktop too. Files come and go on a card, or as series of QR codes in the BBQr format.

**For test coins only.** It works on the test networks, has run in an emulator but on no device, and
nobody else has reviewed it. [REPORT.md](REPORT.md) has the verdict.

The signer can spend from single-key `tb1p` and `tb1q` addresses in the same payment.
See the [Taproot report](docs/taproot-report.md) for the checks and their limits.

## Try it

```sh
nix develop ./signer#window
cd signer/simulator
cargo run --release -- CARD                         # a folder takes the place of the card
```

Escape cancels. Press `y` on the last page to sign. With **Sparrow** 2.5.7:

1. *Show the account*, choose *SegWit (tb1q)* or *Taproot (tb1p)*, then the account number.
   Use *Save to the card* or *Show as QR codes*. The CLI equivalent for Taproot is
   `descriptor --taproot 0`. In Sparrow, import the file as an *Output Descriptor*.
2. To receive, open Sparrow's *Receive* tab and choose *Show an address* on the signer. Pick the same
   kind and account. The signer starts at address 0. Use the arrows for nearby addresses or press
   `i` to type the number shown by Sparrow. Compare every group of four before sharing the address.
   Press `q` for a QR code alongside the text. Use the number Sparrow shows. By default it searches
   only 20 addresses beyond the last one it has seen used.
3. Save the PSBT into the folder or use *File > Show PSBT as QR*. The shorter *Show QR* omits
   previous transactions. It works only for a Taproot-only payment.
4. *Sign a file*, read the pages, `y`, *Save to the card*. Load the signed file in Sparrow.

F2 reads QR texts from `scan.txt` in the folder. The [CLI](cli/) shows the same pages with
`sign IN OUT`. Use `descriptor` to export an account or `address [--taproot] ACCOUNT INDEX`
to print the receiving address alone.

## New words from dice

For a test wallet, choose *New words from dice* and then *12 words* or *24 words*. Use a fair
six-sided die. One die thrown many times is fine. If you use several, read them in the same
order each time. Enter each result as it comes. The Q takes the number keys and the Specter board
has six buttons. *Delete* takes back the last throw. The minimum is 50 for 12 words and 99 for
24 words. Up to 256 throws fit in the fixed buffer and keep the calculation short. The words depend
on the throws alone.

Keep people and cameras away. Write all the numbered words on paper, in order. Type them back
into the usual word entry before choosing a passphrase. If a word differs, the signer names its
position and lets you see the words again. An unusually frequent face or a short repeated pattern
means you must start over with fresh throws. Passing these checks gives no assurance that the die is fair.

For a disposable comparison, enter the same throwaway numbers in the signer and on an offline
computer. Pass the ASCII digits to `sha256sum` with no spaces or newline in the message. Use the
first 32 hex digits for 12 words or all 64 for 24 in an offline BIP-39 entropy-to-words calculation.
Compare every word. The tests use `sha2` and `bip39` and check the published dice-only example.
The CLI takes one line on standard input with `oxivault-signer dice 12` or `oxivault-signer dice 24`.
**Never enter the throws of a wallet in use into a computer.** Keep the paper copy private.
[Calculation, checks and limits](docs/core-report.md#dice)

## Firmware for the Coldcard Q

```sh
sh signer/scripts/twice.sh      # signer.dfu and trial.dfu in signer/.work/images, signed with the public key
```

The boot program warns about the public key for about 20 seconds. Hold Cancel at startup for the
updater, or choose *Update*. It also opens after a crash. It checks the image on the upper card,
shows the signer and version, asks for a PIN and confirms before installation.

Leave power connected and the card in the upper slot until the Q restarts and shows a menu or asks
for the PIN. In the emulator, the boot program was still writing flash 1.7 seconds into installation.
A power cut then required [the same file on the card](docs/updater-report.md).

The signer cannot install firmware or overwrite a file. *Forget the words*, five minutes idle,
*Update* and *Switch off* wipe its memory.

`trial.dfu` is for a first try on a device, and has no signer. It tests the hardware, and has a second way
back over USB: `oxivault-signer-image send /dev/hidrawN FILE`. There you type the PIN on the computer, which then knows it: use a PIN
that you use nowhere else. The cable stops with seven attempts left. Only the device's own pages can
use those attempts. The signer image has no USB update path.
**Before you try it on a device**, follow [docs/first-device.md](docs/first-device.md), and read the table in
[REPORT.md](REPORT.md).

## Firmware for the Specter DIY board

`sh signer/scripts/disco-image.sh FOLDER` builds `trial.bin`, which tests the hardware, and `signer.bin`. The signer
has the same program as on the Q and [pages for a finger](touch/). There is no *Update*, because the board is loaded
by its own programmer. [The report](docs/specter-board.md) has the evidence. **Before you try it on a board**,
follow [docs/first-specter.md](docs/first-specter.md).

## What is proven

For every input that Rust allows, on 32-bit and 64-bit machines:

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
| K1, K2 | Words are accepted exactly if BIP-39 allows them, and give its seed. Each key is the one that BIP-32 derives at its path. |
| P1 | A file is accepted exactly if it is a valid PSBT within the limits, and it has one meaning. |
| T1, T3 | Every public function returns, without a panic, an overflow or an endless loop. A review comes back exactly when the specification allows one. |
| T4, T6, G3 | The fee is the sum of the reviewed spent amounts minus all outputs. See the fee rule below. Every output is shown, and the sums add up. |
| O1, L1 | Change pays the change branch of the purpose and account shared by all inputs, with an index below 100,000 and at most 100 above the highest input index. Our other outputs are shown with their paths. |
| A1 | The text shown for an output is the address of its script. |
| R1, R2 | A receiving address is the test-network address of the key at the requested external path. If a file pays that script and claims the path for that wallet, the review shows the output as our own. |
| T7, D1, G2 | Only approval gives a signing request. Each digest is BIP-143 ALL or BIP-341 DEFAULT for the approved transaction. |
| U1 to U3 | Installation requires a complete, verified image for this device signed by a known key, a successful PIN result and confirmation for that image. |
| U4 | The core requires a fresh PIN entry per login and a consent call for each of the last seven attempts. Fake-device tests check the prompts and that trial USB stops at seven. |
| B1 | Joining what the splitter wrote gives the same file. The joiner gives a file only when every part is there, and never mixes parts with different headers. |

Read the specification first: [`Spec/Review.lean`](proofs/OxivaultSigner/Spec/Review.lean) says when
a file may be reviewed, [`Spec/Pages.lean`](proofs/OxivaultSigner/Spec/Pages.lean) what the user reads,
and the files beside them transcribe the BIPs and standards. They mention no Rust. Then read
[`Theorems.lean`](proofs/OxivaultSigner/Theorems.lean) and
[`UpdaterTheorems.lean`](proofs/OxivaultSigner/UpdaterTheorems.lean), and the folder
[`Meaning/`](proofs/OxivaultSigner/Meaning), which connects the two.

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
cannot spend the real coins. The [fee argument](docs/taproot-report.md#digests-and-fee)
explains the assumptions. The file alone cannot establish that a coin exists.

## What is not proven

- **What happens on the glass.** X3 says which text was current. It does not cover the drawing of the
  letters, the display itself, or whether the user looked. Tests read every page back from the pixels.
- **The hardware of the Q**: the crate `q/` with all the unsafe code, the boot program and the chip. The
  journeys run it against the vendor's own programs in an emulator.
- **Reading and writing the card's file system**, the crate `files/`. Its tests cut the power at every block.
- **The screens, the command line and the exported account.** They are tested, including the receiving
  address and its QR picture. That there is no way to
  a signature around the session is checked by the compiler, in [`only_way.rs`](core/src/only_way.rs).
- **QR codes beyond their text**: the picture, the scanning, and the compression that BBQr allows. Two
  parts of different files with equal headers and sizes can be joined. The result must then still be a
  valid PSBT, and its own review must be approved.
- **The curve library.** The theorems on keys and signatures assume the laws in
  [`Meaning/Curve.lean`](proofs/OxivaultSigner/Meaning/Curve.lean). Tests exercise those hypotheses.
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

## Limits

- **Never type real words on the Specter board.** No procedure for real words exists yet.
  With the memory lock open, a computer on the ST-LINK plug can replace the program and may
  read memory. That removes the separation between signer and computer. The published test
  words put no real money at risk.
- **A second file is a second payment** even if the computer says the first failed and asks you
  to sign again, because both can go through and the signer keeps no record of what it signed.
- PSBT version 0, with 1 to 64 inputs and 1 to 64 outputs. Bitcoin Core 32 needs `psbt_version=0`.
  Sparrow writes version 0. The global part, each input and each output has at most 40 fields. A file
  has at most 160 KB, and has to be on the card itself, not in a folder.
- Cards above 256 GB can be read but not written. QR codes are the other way out.
- Every input belongs to the wallet. Paths are `m/84'/1'/account'/change/index` (P2WPKH, ALL)
  or `m/86'/1'/account'/change/index` (Taproot, DEFAULT). An explicit signature type must match.
  Taproot claims need an internal key and an origin with zero leaf hashes. No script trees or annex.
  All-Taproot payments can supply the spent outputs alone. Otherwise include every previous
  transaction. Any transaction supplied must agree with the spent output.
- An input can ask that its coin has a number of confirmations first (BIP-68). The page *Age of the coins*
  shows the largest number of all inputs. Sparrow asks for this in about half of its Taproot payments,
  with a number that the coin has already (BIP-326). The network ignores it in version 1. The page comes there too.
  A delay in time instead of blocks is refused in every version.
- The signer refuses a time lock of 500,000,000 or more unless every input sequence is final. With any
  nonfinal sequence it shows every nonzero lock height before approval, and the payment can be mined only
  after that block.
- The signer knows neither the current height nor the age of a coin. Do not pay again if a payment
  with one of these pages has yet to arrive.
- English words. The passphrase is printable ASCII.
- An output must have an address or start with `OP_RETURN`.

The core has no heap, no dependencies and no unsafe code. The screens have no heap either.

## How to reproduce

You need Linux on x86-64, [Nix](https://nixos.org/download) with flakes, and about 20 GB of disk.
Every tool is pinned in [`flake.nix`](flake.nix). Lean 4 v4.37.1 checks the proofs.

```sh
nix develop ./signer              # enter the pinned tools
sh signer/scripts/setup.sh        # once: fetch Mathlib and build the Aeneas library
sh signer/scripts/emulator.sh     # once: the emulator, and the official firmware for it
sh signer/scripts/factory.sh      # once, an hour: a unit with a PIN, by the official firmware
sh signer/scripts/quick.sh        # after each change
sh signer/scripts/full.sh         # all checks
```

The [checks](docs/checks.md) cover the translation, proofs, comparisons, deliberate
faults, [hostile input](docs/hostile-input-report.md), five target builds and emulated journeys. No hardware is needed.

## Layout

Start with [review](core/src/review.rs), [pages](core/src/pages.rs) and [session](core/src/session.rs).
[The screen](screen/) runs on the [simulator](simulator/), the [Q](firmware/) and the
[Specter board](specter/). See also the [curve](curve/), [comparisons](compare/),
[test data](compare/data/README.md), [hostile input](hostile/),
[journeys](journeys/) and [proof examples](proofs/OxivaultSigner/Run.lean).

[THIRD-PARTY.md](THIRD-PARTY.md) lists what comes from others, with the licences.
