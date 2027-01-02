# Proven signing core

What a Bitcoin signer does from seed words and a PSBT file to a signed file, written in plain Rust and
proven in Lean 4. It derives the keys, checks the file, leads the user through the outputs, totals, fee
and any effective lock height, and signs once the user approves the last page. The proofs are about the Rust itself:
[Charon and Aeneas](https://github.com/AeneasVerif/aeneas) translate it to Lean, and the theorems speak
about the translation. The same code compiles for five kinds of device.

Around it is firmware for a Coldcard Q, with an updater that can bring back the official one, for the
STM32F469I-DISCO, the board of Specter DIY, which is used by touch, and for the Sipeed Maix Cube with its three
buttons. The screens run in a simulator on the desktop too. Files come and go on a card, or as series of QR codes
in the BBQr format.

**For test coins only.** It works on the test networks, has run in an emulator but on no device, and
nobody else has reviewed it. [REPORT.md](REPORT.md) has the verdict.

The signer can spend from single-key `tb1p` and `tb1q` addresses in the same payment.
See the [Taproot report](docs/taproot-report.md) and the [shared-wallet guide](docs/shared-wallets.md).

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

## Shared wallets

The coins can belong to several signers, for example two of three. *Shared wallets* is the last entry in the menu
of an unlocked wallet. *Export this key* gives Sparrow this signer's key. Then open the list of all signers from the
card or a QR code, and compare every signer's fingerprint, path and key before you approve it. **Compare address 0 on
all signers before the first deposit.** Keep a full copy of the list with each signer's backup.

*Save the approval* writes a file with which this signer opens the list again after one page. An older approval stays
valid until every copy of its file is destroyed. The [guide](docs/shared-wallets.md) has the steps and the limits.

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

## Seed words as a code on paper

*Scan the words* stands beside *Type the words* and takes 12 or 24 words from a
[SeedQR](https://github.com/SeedSigner/seedsigner/blob/dev/docs/seed_qr/README.md). The signer shows them once with
their numbers, asks for the passphrase and names the wallet, as after typing.

| | Standard SeedQR | CompactSeedQR |
|---|---|---|
| Coldcard Q, Specter board | Yes | No: what their scanners send does not keep every byte as it is in the code |
| Maix Cube | Yes | Yes |
| Coldcard Mk4 | It has no scanner | It has no scanner |

After *New words from dice* you can choose *Draw it on paper*. Draw 25 by 25 empty squares for 12 words, or 29 by 29 for
24. The display shows five by five of them at a time, with their place: *B3* is the second row of parts and the third
part in it. Fill the squares that are black. A dot is a square that stays white. Then *Scan the drawing* tells whether it
gives the same words. The Mk4 cannot tell: check its drawing with a signer that has a scanner. It is always a Standard
SeedQR, because all three scanners read it. An open wallet has no words any more, so the code can only be drawn while
they are new.

- **Whoever finds or photographs the paper has the words.** The code is no protection. Keep it like the written words, and
  let no phone look at it.
- The passphrase is not in the code. Without it the same words open another wallet.
- Keep the written words too. A drawn code can become unreadable as a whole.

*Check a backup*, with a wallet open, takes words and a passphrase once more, typed or scanned. It says whether they make
the same wallet, and shows both fingerprints. It compares the keys, so an equal fingerprint alone is not enough. The open
wallet stays as it is.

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
*Update* and *Switch off* wipe its memory. A card that answers very slowly can keep the device at its
work for more than five minutes, no key counts meanwhile, and the device locks when the work ends.

`trial.dfu` is for a first try on a device, and has no signer. It tests the hardware, and has a second way
back over USB. Run `oxivault-signer-image send /dev/hidrawN FILE` and type the PIN at the computer with
terminal echo disabled. Use a PIN that you use nowhere else. The cable stops with seven attempts left.
Only the device's own pages can use those attempts. The signer image has no USB update path.
**Before you try it on a device**, follow [docs/first-device.md](docs/first-device.md), and read the table in
[REPORT.md](REPORT.md).

## Firmware for the Coldcard Mk4

`sh signer/scripts/twice.sh mk4` builds `signer.dfu` and `trial.dfu` in `signer/.work/images-mk4`.
The signer reads and writes files on microSD and shows receiving addresses as QR codes. On the last
payment review page, press `3` to sign. Try the keypad on a desktop with
`cargo run --release -- --mk4 CARD` in `signer/simulator` from the window shell.

The trial tests the OLED, all 12 keys and the microSD slot. Choose *Update* or hold X at startup to
open the updater. The trial can restore the official firmware by microSD or USB. See the
[Mk4 walkthrough](docs/first-mk4.md) and the [recovery report](docs/coldcard-mk4.md).

## Firmware for the Specter DIY board

`sh signer/scripts/disco-image.sh FOLDER` builds `trial.bin`, which tests the hardware, and `signer.bin`. The signer
has the same program as on the Q and [pages for a finger](touch/). There is no *Update*, because the board is loaded
by its own programmer. [The report](docs/specter-board.md) has the evidence. **Before you try it on a board**,
follow [docs/first-specter.md](docs/first-specter.md).

## Firmware for the Sipeed Maix Cube

`sh signer/scripts/cube-image.sh FOLDER` builds `trial.bin` and `signer.bin`. Payments come and go on the card,
or as QR codes that the camera [reads](sight/).
Try the [three buttons](buttons/) on a desktop with `--cube CARD` in the simulator. The Cube has no PIN and no secure
element. The [notes](docs/maix-cube.md) have the evidence. **Before you try it**, follow
[docs/first-maix-cube.md](docs/first-maix-cube.md).

## Proofs and fee checks

The [proof guide](docs/proofs.md) lists the verified contracts, their assumptions and limits.
It also explains when a payment needs every previous transaction and when the fee warning appears.

## Limits

- **Never type real words on the Specter board or the Maix Cube.** No procedure for real words exists yet.
  A computer on the programming cable can replace the program and may read memory. That removes the separation between signer and computer. The published test
  words put no real money at risk.
- **A second file is a second payment** even if the computer says the first failed and asks you
  to sign again, because both can go through and the signer keeps no record of what it signed.
- PSBT versions 0 and 2, with 1 to 64 inputs and 1 to 64 outputs. Bitcoin Core 32 writes version 2
  by default. Sparrow 2.5.7 saves version 0. The signer keeps the version and shows the same pages
  for the same payment. If a file still allows inputs or outputs to change, finish choosing them
  in the wallet and export a fixed payment.
- The global part, each input and each output has at most 40 fields, and an
  input at most 39 before this signer adds its signature. A file has at most 160 KB, and has to be on the
  card itself, not in a folder.
- The signer writes to FAT32 volumes of at most 8,447,998 data clusters. That is about 258 GiB at
  32 KiB per cluster. Use a FAT32 card of at most 256 GB or show the signed file as QR codes on a
  device that supports them.
- Every input belongs to the wallet. Paths are `m/84'/1'/account'/change/index` (P2WPKH, ALL)
  or `m/86'/1'/account'/change/index` (Taproot, DEFAULT). In a shared wallet they are
  `m/48'/1'/account'/2'/change/index` (P2WSH, ALL). An explicit signature type must match.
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

`full.sh` also needs a Coldcard Mk4 with a PIN, saved as `signer/.deps/states/mk4/6-pin.state`.
Run `sh signer/scripts/factory.sh mk4` to make it in the emulator. See the [Mk4 replay](docs/coldcard-mk4.md#replay).

The [checks](docs/checks.md) cover the translation, proofs, comparisons, deliberate
faults, [hostile input](docs/hostile-input-report.md), five target builds and emulated journeys. No hardware is needed.

## Layout

Start with [review](core/src/review.rs), [pages](core/src/pages.rs) and [session](core/src/session.rs).
[The screen](screen/) runs on the [simulator](simulator/), the [Q](firmware/) and the
[Specter board](specter/), [Maix Cube](maix/). See also the [curve](curve/), [comparisons](compare/),
[test data](compare/data/README.md), [hostile input](hostile/),
[journeys](journeys/) and [proof examples](proofs/OxivaultSigner/Run.lean).

[THIRD-PARTY.md](THIRD-PARTY.md) lists what comes from others, with the licences.
