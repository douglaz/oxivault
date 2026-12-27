# Proven signing core

What a Bitcoin signer does from seed words and a PSBT file to a signed file, written in plain Rust and
proven in Lean 4. It derives the keys, checks the file, leads the user through pages that tell what the
transaction does, and signs once the user approves the last page. The proofs are about the Rust itself:
[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate it to Lean, and the theorems speak
about the translation. The same code compiles for five kinds of device.

Around it is firmware for a Coldcard Q, with an updater that can bring back the official one, and for the
STM32F469I-DISCO, the board of Specter DIY, which is used by touch. The screens of the Q run in a simulator on
the desktop too. Files come and go on a card, or as series of QR codes in the BBQr format.

**For test coins only.** It works on the test networks, has run in an emulator but on no device, and
nobody else has reviewed it. [REPORT.md](REPORT.md) has the verdict.

## Try it

```sh
nix develop ./signer#window
cd signer/simulator
cargo run --release -- CARD                         # a folder takes the place of the card
```

The keyboard is the device's: Escape cancels, `y` signs on the last page. With **Sparrow** 2.5.7:

1. *Show the account*, *Save to the card*. In Sparrow, import the file as an *Output Descriptor*, not as
   a Coldcard: for that Sparrow leaves out the previous transactions, and the signer needs them.
2. Make a payment, and save the PSBT into the folder. Or use *File > Show PSBT as QR*. The button *Show
   QR* leaves them out too.
3. *Sign a file*, read the pages, `y`, *Save to the card*. Load the signed file in Sparrow.

The window has no camera: F2 takes the texts of QR codes from the file `scan.txt` in the folder. The
command line in `cli/` (`sign IN OUT` and `descriptor`) shows the same pages.

## Firmware for the Coldcard Q

```sh
sh signer/scripts/twice.sh      # signer.dfu and trial.dfu in signer/.work/images, signed with the public key
```

At every start the boot program warns for about 20 seconds, because the key is public. Then the updater
comes first. It stays if you hold Cancel until its page is there, if you chose *Update* before, or if the
firmware stopped by a mistake last time. It checks all of a `.dfu` file from the upper slot, says who signed it
and which version it is, takes the PIN, asks once more, and has the boot program install it.

Otherwise the signer runs, under a watchdog, and cannot install anything. Its memory is wiped by *Forget the
words*, by five minutes without a key, by *Update* and by *Switch off*. It never writes over a file.

`trial.dfu` is for a first try on a device, and has no signer. It tests the hardware, and has a second way
back over USB: `oxivault-signer-image send /dev/hidrawN FILE`. There you type the PIN on the computer, which then knows it: use a PIN
that you use nowhere else. The other image never has that; the gate looks.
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
| X1, X2 | Each text is the specification's text of its value, and different amounts, paths, addresses and data have different texts. The pages hold every output with its amount and its full address or path, the totals, the fee and the warnings. Nothing is cut off, and two reviews with the same pages tell the same. |
| E2 | If one run from words and a file gives a signed file, then everything in E1 holds, each key is the BIP-32 key of these words at its path, and S1 and W1 hold. |
| E1 | All of the below but B1 together, for one run from words and a file to the digests. |
| S1 | Before a byte of the signed file is written, the verifier has accepted one signature for each input, for its digest and the key that owns it. |
| W1 | The signed file is the approved file with one signature more for each input, in DER, and nothing else is different. |
| H1, H2 | SHA-256, RIPEMD-160, SHA-512, HMAC and PBKDF2 equal their standards. |
| K1, K2 | Words are accepted exactly if BIP-39 allows them, and give its seed. Each key is the one that BIP-32 derives at its path. |
| P1 | A file is accepted exactly if it is a valid PSBT within the limits, and it has one meaning. |
| T1, T3 | Every public function returns, without a panic, an overflow or an endless loop. A review comes back exactly when the specification allows one. |
| T4, T6 | The fee is exact, from previous transactions whose IDs the core computes itself. Every output is shown, and the sums add up. |
| O1, L1 | Change pays a key of the wallet on the change branch, in the one account that all inputs use, with an index at most 100 above the highest of the inputs. Our other outputs are shown with their paths. |
| A1 | The text shown for an output is the address of its script. |
| T7, D1 | Only an approval gives a signing request. Each digest is the BIP-143 digest of the approved transaction. |
| U1 to U4 | The updater asks for an installation only if the whole image is in the memory, its digest has a signature by a known key, it is for this device, the PIN was right, and the user agreed after the page that names it. A PIN is tried only after it was typed again, and each of the last 7 attempts needs a yes of its own. |
| B1 | Joining what the splitter wrote gives the same file. The joiner gives a file only when every part is there, and never mixes parts with different headers. |

Read the specification first: [`Spec/Review.lean`](proofs/OxivaultSigner/Spec/Review.lean) says when
a file may be reviewed, [`Spec/Pages.lean`](proofs/OxivaultSigner/Spec/Pages.lean) what the user reads,
and the files beside them transcribe the BIPs and standards. They mention no Rust. Then read
[`Theorems.lean`](proofs/OxivaultSigner/Theorems.lean) and
[`UpdaterTheorems.lean`](proofs/OxivaultSigner/UpdaterTheorems.lean), and the folder
[`Meaning/`](proofs/OxivaultSigner/Meaning), which connects the two.

## What is not proven

- **What happens on the glass.** X3 says which text was current. It does not cover the drawing of the
  letters, the display itself, or whether the user looked. Tests read every page back from the pixels.
- **The hardware of the Q**: the crate `q/` with all the unsafe code, the boot program and the chip. The
  journeys run it against the vendor's own programs in an emulator.
- **Reading and writing the card's file system**, the crate `files/`. Its tests cut the power at every block.
- **The screens, the command line and the exported account.** They are tested. That there is no way to
  a signature around the session is checked by the compiler, in [`only_way.rs`](core/src/only_way.rs).
- **QR codes beyond their text**: the picture, the scanning, and the compression that BBQr allows. Two
  parts of different files with equal headers and sizes can be joined. The result must then still be a
  valid PSBT, and its review tells what it does.
- **The curve library.** The theorems on keys and signatures assume the laws in
  [`Meaning/Curve.lean`](proofs/OxivaultSigner/Meaning/Curve.lean). They are hypotheses, not axioms, and
  tests check them on the real libraries: `libsecp256k1` signs, and HACL\*'s verifier, which shares no
  code with it, checks. Nothing is assumed about the signatures that come out.
- That a transaction ID stands for one transaction, and which reason a refusal gives.
- Stack use, timing, wiping of memory, and anything the compiler does after the Rust source.
- That the translation is right. Trusted: Charon, Aeneas and its Lean models of Rust's standard
  library, Lean's kernel, and `rustc`. This project adds no model of its own.
- Lean's libraries. Mathlib and the packages below it come compiled, from Mathlib's own cache, and are not checked
  again here. `setup.sh` takes them only if all files that Lean reads there give the digest in
  `proofs/libraries.sha256`, as they did when the proofs were made.

The proofs rest on Lean's three standard axioms and nothing else. The gate checks every declaration.

## Limits

- PSBT version 0, with 1 to 64 inputs and 1 to 64 outputs. Bitcoin Core 32 needs `psbt_version=0`.
  Sparrow writes version 0. A file has at most 160 KB, and has to be on the card itself, not in a folder.
- Every input is the wallet's own, spends a P2WPKH output, and comes with its previous transaction.
  Paths are `m/84'/1'/account'/change/index`. Signatures are of type ALL.
- English words. The passphrase is printable ASCII.
- An output must have an address or start with `OP_RETURN`.

The core has no heap, no dependencies and no unsafe code. The screens have no heap either.

## How to reproduce

You need Linux on x86-64, [Nix](https://nixos.org/download) with flakes, and about 20 GB of disk.
Every tool is pinned in [`flake.nix`](flake.nix).

```sh
nix develop ./signer              # enter the pinned tools
sh signer/scripts/setup.sh        # once: fetch Lean's libraries, prebuilt
sh signer/scripts/emulator.sh     # once: the emulator, and the official firmware for it
sh signer/scripts/factory.sh      # once, an hour: a unit with a PIN, by the official firmware
sh signer/scripts/quick.sh        # after each change
sh signer/scripts/full.sh         # everything below
```

| Script | What it does |
|---|---|
| `quick.sh` | Format, Clippy, Rust tests, a fresh translation compared with the committed one, the proofs, the axioms |
| `translate.sh` | Writes `Generated/` again after the Rust changed, and `split.py` cuts it into one file for each topic. Never edit those files |
| `faults.sh` | Puts 196 deliberate faults into the Rust, one at a time. Each must make a proof fail, or for 4 of them a check by the compiler |
| `regtest.sh` | Has Bitcoin Core mine what the command line signs, on a private chain, and looks for secrets in its memory |
| `window.sh` | BBQr's reference implementation and ZBar against ours, the simulator's window, and Sparrow making two payments with it |
| `secrets.sh` | Looks for branches and memory indexes that depend on a secret, in the hashes for keys |
| `builds.sh` | Compiles the core for the five targets and the whole signer for Cortex-M4, measures them, and fails above the stack limits |
| `twice.sh` | Builds the images in two folders, compares every byte, and checks their size, their stack and that only the trial image has USB |
| `journeys.sh` | Uses an emulated Q: there and back, payments that Bitcoin Core mines, every page beside the simulator, secrets in the memory, crashes, power cuts, and faults that must be seen. `full.sh` runs one of each kind, `journeys.sh all` every one |
| `disco.sh` | The same for the Specter DIY board, on both of its panels |
| `full.sh` | All of it from a clean build, plus the comparison with other crates and a second check of every proof by Lean's own checker |

## Layout

- `core/`: the proven Rust. Start at `src/review.rs`, `src/pages.rs` and `src/session.rs`.
- `screen/`: the screens, for any hardware behind its trait `Device`. `simulator/`: the desktop as such
  hardware, and [pictures of the screens](simulator/frames), which its tests compare.
- `curve/`: the curve operations, with [HACL\*'s files](curve/hacl/README.md) unchanged.
- `firmware/`: the program of the Q. `updater/`: its updater, for any hardware. `q/`: the hardware.
  `image/`: makes, checks and sends images. `journeys/`: drives the emulator.
- `specter/`: the program of the Specter DIY board. `touch/`: its pages. `disco/`: the hardware, and the trial.
  `journeys/disco/`: drives its emulator.
- `files/`: the files on a card. `card/`: what both devices do with them.
- `cli/`: the command-line signer. `device/`: the calls that firmware would make, to measure them.
- `compare/`: tests against the `bitcoin`, `bip39`, `miniscript` and `k256` crates, on
  [official data](compare/data/README.md) and random input.
- `proofs/`: the specification, the theorems, the proofs, and [examples](proofs/OxivaultSigner/Run.lean).
- `scripts/`: the gates.

[THIRD-PARTY.md](THIRD-PARTY.md) lists what comes from others, with the licences.
