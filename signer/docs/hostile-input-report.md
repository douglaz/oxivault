# Damaged and hostile input

**Verdict: good, after eight fixes.** Eight defects of the signer were found and fixed, four of them serious. None could sign something that was not
shown, or gave away a secret. Three facts that the pages leave out are open, for the owner to decide. All of
this ran on a computer and on emulated boards. Nothing has run on a device.

## How

Six targets give the signer what a card, a camera, a computer or a hand could give it.
[libFuzzer](https://llvm.org/docs/LibFuzzer.html) changes the input and keeps what reaches new code. Each target builds
its input with a structure (a payment, a card, a series of codes, a script of keys) and then damages it, so that most
inputs get past the first check. The answer is compared with a second program that was written from the
format's rules or by somebody else. The code is in [`hostile/`](../hostile), outside every build of the signer.

| Target | What it gives | What must hold |
| --- | --- | --- |
| `card` | FAT12, 16 and 32 with damage in the boot block, tables and folder. Cards that fail, change, or lose power in the middle of a write | The files are those that a second reader finds. A new file is there as a whole or not at all, and read back. Everything else is as before |
| `curve` | Keys, digests, signatures, scalars at the borders, single changed bits | HACL\* and `schnorr.c` accept what both `libsecp256k1` and `k256` accept, with a low S |
| `payment` | Payments with 1 to 65 inputs and outputs of both kinds, changed by fields and by bytes | The `bitcoin` crate and a second reading of BIP-174 and BIP-371 give the same transaction, amounts, fee, own keys, change, warnings and digests. The outputs can be rebuilt from the text of the pages alone. The signed file is the input and good signatures. Refused if and only if a rule says so. The same answer twice, whatever the memory held |
| `codes` | BBQr series in any order, repeated, damaged, from two files, with wrong counts | A model over sets of parts takes the same parts and gives the same file. What the signer shows as codes comes back whole |
| `program` | The whole program on both boards: words, passphrase, keys, touches, cards, codes, waiting, power cuts | A file that leaves was judged good, was shown page by page and was approved at the end, by a whole touch of *Sign* on the touch board. After five minutes the words are gone. No words or keys in the memory that the program borrows, no picture stays, no file on the card is changed. The watchdog's food lasts |
| `updater` | Firmware files, cards that change, memory that forgets, the PIN, the USB road over a bad wire | The boot program is asked to install only a whole image with a good signature, which was shown and wanted. No attempt at the PIN without a question when few are left |

`curve` and `payment` run C code, with the sanitizers for addresses and undefined behaviour. The others are safe Rust
and run without them, about nine times as fast. The size of the stack is not measured here but by `builds.sh` and the
journeys.

**The rules can fail.** `hostile.sh faults` puts 25 deliberate faults into a copy of the signer, at least three for
each target, and every one breaks a rule.

## What ran

| Target | Processor time | Kept | Code reached (edges) in the last run |
| --- | --- | --- | --- |
| `card` | 13 h | 181 | 2231 to 2232 in an hour |
| `curve` | 9 h 45 min | 74 | 1615 to 1616 in an hour |
| `payment` | 32 h, of these 21 h with sanitizers | 300 | 6084 to 6085 in an hour |
| `codes` | 4 h | 73 | 1401 to 1403 in an hour |
| `program` | @P@ | 330 | @PE@ |
| `updater` | @U@ | 210 | @UE@ |

@LAST@

Every journey of the Q ran once: 83, all as they should be. This took 3 hours on 6 processors.

## Coverage

Lines of the signer that some input reaches (`hostile.sh coverage`):

@COV@

**What no target reaches:**

- *Refusals that cannot happen.* Most of the lines in the core that are left refuse what an earlier check has already
  refused, or what the theorems rule out: a buffer too small, an index out of range, a wrong signature from our own
  curve. A few need a hash that nobody can find, such as a key that is no point.
- *What only the vendor's key opens.* Nobody here can sign an official image, so the pages for it and the page "No way back"
  are not seen here. The journey back to the official firmware shows them.
- *What is not there on a computer.* The pauses of the outer memory (`updater/src/outer.rs`), the display's own part of
  `frame.rs`, the blinding of the curve with noise, and all of `firmware/` and `specter/`. The journeys run these
  on the emulated boards, and there only with honest input and with faults of the card, the scanner and the power.
- *The HACL\* code for signing.* The signer only verifies with it.
- *The vendor's boot program and the scanner's own firmware.*
- *Time.* The targets count portions of food for the watchdog. How long a portion takes only the emulated boards tell.

## Findings

| | What went wrong | Now |
| --- | --- | --- |
| F1, P1 | Saving wrote over a cluster of another file, if the card's table wrongly called it free | Clusters that a file uses are never taken |
| F2, P1 | On a card without reserved blocks, saving wrote over the boot block | Refused |
| F3, P1 | A PSBT file with many tiny fields kept the signer busy so long that the watchdog started the device again, which forgets the words | At most 40 fields in a map, with proof. The worst file leaves the Q's watchdog waiting for 1.6 s of 4 |
| F4, P3 | The updater read the folder once for each firmware file, minutes with thousands of them | One look |
| F5, P3 | The updater showed a cut name for a long one | Names that do not fit are not listed |
| F6, P2 | Saving to a FAT32 card of 2 TB used up the watchdog's food, every time | The signer says that it cannot write to this card |
| F7, P3 | The computer's program for the USB road said "installs it now" although the device had refused | It says so |
| F8, P1 | On a FAT32 card whose folder goes on in its own start or in a file, saving wrote over that file or over the folder | The folder must go on in a cluster of its own, or the signer does not save |
| F9, P3 | The journey `cut-14` expected the wrong end, so that not all journeys passed. The boot program was right | The journey expects what the boot program should do |

F1, F2, F7 and F8 came from the fuzzer, and their inputs are stored. F3 to F6 came from reading the code for the
targets, F9 from running every journey. Each has a test. The first fix of F3 allowed 100 fields. A measurement on the emulated Q showed that it was not
enough: 3.4 s of 4. The journeys of both boards now measure the worst file.

## A dishonest computer

[`attacks.rs`](../hostile/tests/attacks.rs) asks for many signatures with files that differ in one thing each: kinds of
input, amounts, what the file says beside the previous transaction, sequence numbers, lock time, version, order,
other coins, paths of change, keys of others.

- No signature of one review is good for a transaction with another meaning. Lying about one amount in each of two
  files gives nothing, because the signer wants every previous transaction as soon as one input is P2WPKH.
- No nonce comes twice for two digests.
- An output is called change only if it is. Foreign, doubled and far away keys are refused or shown with their address.

**What the pages do not say.** These change what is signed and not what is shown:

1. *Which coins are spent* (P2). A computer that says "that failed, once more" and gives other coins of the same amounts
   gets a second good payment to the same payee, behind the same pages.
2. *The lock time* (P2). A payment that is valid only in ten years looks like any other. The computer can keep it.
3. *Version, sequence numbers and order* (P3). They decide whether the fee can be raised later.

**For the owner:** is a sentence in the guide enough for the first, or should the last page show a mark of the coins?
Should a lock time be shown, or refused? The signer has no clock.

## In the gate

`full.sh` runs the attacks, every stored input and 20 seconds of fuzzing for each target. A campaign is
`hostile.sh long TARGET SECONDS`, then `hostile.sh keep TARGET`.
