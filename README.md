# OxiVault

A Bitcoin signer for small devices, in Rust. Its core is safe Rust, with formal proofs about that code itself.

It takes seed words and a payment file (PSBT), shows the outputs, totals, fee and any effective lock height,
and signs only after the user approves the last page. Files come and go on a microSD card or as QR codes.
The signer uses no USB and no radio, and never stores the words: they are typed in at each use, or scanned from a QR
code on paper. The unsafe code that drives the hardware is in crates of its own.

> ⚠️ **For test coins only.** It works on Bitcoin's test networks, has run in emulators but **on no real
> device**, and nobody outside the project has reviewed it. Never type the words of a wallet with real money.

## State

| | |
|---|---|
| Coldcard Q | Firmware with its own updater. Rehearsed in an emulator, with the way back to the official firmware |
| Coldcard Mk4 | The same, for its small display and twelve keys |
| Specter DIY board (STM32F469I-DISCO) | Firmware used by touch. Rehearsed in an emulator |
| Sipeed Maix Cube | Firmware used with three buttons, a card, and QR codes by its own camera. Rehearsed in an emulator. The device has no PIN and no secure chip |
| Desktop | A simulator of the screens, and a command line |
| Payments | Single-key SegWit (`tb1q`, BIP-84) and Taproot (`tb1p`, BIP-86), including mixed payments. Bitcoin Core and Sparrow accept the signed files |
| Address proofs | [Sign a message](signer/docs/messages.md) for a single-key SegWit or Taproot address with Sparrow |
| Shared wallets | 2 to 5 signers, of which at least two must sign ([guide](signer/docs/shared-wallets.md)) |
| New words | From throws of a die, on the device itself |
| Words on paper | Written down, and as a QR code that you [draw by hand](signer/README.md#seed-words-as-a-code-on-paper) from the display. Every device checks a written backup against the open wallet. All but the Mk4 read the code. **Whoever finds or photographs that paper has the words** |
| Not there yet | A try on a real device, an outside review, real money |

**Trying it on a device can cost you the device and every key on it.** Use one that you can afford to lose and that holds
no wallet, and read the first steps to the end before you begin: for the [Coldcard Q](signer/docs/first-device.md),
the [Coldcard Mk4](signer/docs/first-mk4.md), the [Specter DIY board](signer/docs/first-specter.md) and the
[Maix Cube](signer/docs/first-maix-cube.md).

## What is proven

The Rust core is translated to [Lean 4 v4.37.1](https://lean-lang.org) by
[Charon and Aeneas](https://github.com/AeneasVerif/aeneas), and the theorems are about that translation. Those on keys and
signatures assume that the elliptic curve library keeps stated laws. In short, for any words and any file:

- In the translation, every public function of the core comes to an end without a panic or an overflow.
- A file is read exactly if it is a PSBT of version 0 or 2 within the signer's limits, and it has one meaning.
- A payment gets a review exactly if the specification allows one. Among other things, every input must belong to the wallet
  and every output must be of a kind that can be shown. If any input spends from `tb1q`, include every previous
  transaction. An all-Taproot payment can supply the spent outputs alone.
- The pages show every output, totals, the fee from the reviewed amounts, any effective lock height and the
  longest delay in blocks after a coin. The signer refuses both kinds of lock if they are by time.
- What is called change pays a key of the wallet.
- The session gives a signing request only if each page was its current one at least once and the last key was the approval.
  Whether the page was on the glass, and whether anybody read it, is outside of the proof.
- Each key is the one that BIP-32 derives, and the signed file is the approved file with only the signatures added.

The display, the card, the scanner and the elliptic curve library are **not** proven, but tested. The translator, the compiler,
Lean's libraries and the chip are trusted.
[signer/README.md](signer/README.md) has each theorem, everything that is assumed, and the limits.

## Try it on the desktop

You need Linux on x86-64 and [Nix](https://nixos.org/download) with flakes.

```sh
git clone https://github.com/douglaz/oxivault
cd oxivault
mkdir card                                  # a folder takes the place of the microSD card
nix develop ./signer#window
cd signer/simulator
cargo run --release -- ../../card
```

The keyboard is the device's. [signer/README.md](signer/README.md#try-it) shows how to make a payment with Sparrow on a
test network.

## Documents

| | |
|---|---|
| [signer/README.md](signer/README.md) | The signer: how to use it, what is proven and what is not, how to run the checks |
| [signer/REPORT.md](signer/REPORT.md) | The evidence for the Coldcard Q, and what the firmware relies on |
| [signer/docs/coldcard-mk4.md](signer/docs/coldcard-mk4.md) | The evidence for the Coldcard Mk4 |
| [signer/docs/specter-board.md](signer/docs/specter-board.md) | The evidence for the Specter DIY board |
| [signer/docs/maix-cube.md](signer/docs/maix-cube.md) | The evidence for the Sipeed Maix Cube |
| [signer/docs/core-report.md](signer/docs/core-report.md) | The evidence for the proven core |
| [signer/docs/taproot-report.md](signer/docs/taproot-report.md) | Taproot, mixed payments and the fee rule |
| [signer/docs/updater-report.md](signer/docs/updater-report.md) | The updater of the Coldcard Q, and the way back |
| [signer/docs/hostile-input-report.md](signer/docs/hostile-input-report.md) | Damaged and hostile input: what was tried, found and fixed |
| [signer/THIRD-PARTY.md](signer/THIRD-PARTY.md) | What comes from others, and its licences |

## Development

```sh
nix develop ./signer
sh signer/scripts/setup.sh        # once: fetch Mathlib and build the Aeneas library
sh signer/scripts/quick.sh        # after each change: format, lint, tests, translation, proofs
```

GitHub runs the parts of `quick.sh`. `full.sh` adds the emulated devices, Bitcoin Core, Sparrow, hostile
input and the deliberate faults that the proofs must catch.

## Earlier versions

Until December 2026 this repository held a prototype that shared no code with the signer. It is in the history, and it
is not safe to use.

## License

MIT or Apache-2.0, as you like. There is no warranty. A few folders hold files of others under their own licences, which
are beside them. This project has no connection to the makers of Coldcard, Specter, Maix Cube, Krux or Sparrow.
