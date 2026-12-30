# Report: the way back on the Coldcard Q

**Verdict: Pass with limits.** The official firmware 1.5.3Q installs our image, ours installs the official one
again, and then it takes its PIN and is in the flash byte for byte as published. All of this ran in an
emulator with the vendor's real boot program. **Nothing has run on a device yet.** The limits:

- An emulator cannot show timing, electricity or what its authors misread. The table in the newest report says which facts no
  real Q has confirmed, and what each would cost. Four of them decide about the first try: the card
  recovery after a power cut, the card slot, the system timer in the PIN call, and the watchdog.
- At every start of an image with the public key the boot program shows its own warning for about 20 seconds. Only the
  vendor's key avoids that. The updater comes after it.
- Our update page for USB was tried against the emulator's computer. The program that sends a file to a real
  plug (`image/src/plug.rs`) has not met one.

The report on the proven signing core, unchanged by this step, is [docs/core-report.md](core-report.md).
The Coldcard Mk4 has its own [hardware table and emulated recovery results](coldcard-mk4.md).

## What was proven

| | For every row of calls to the updater, whatever the card and the computer send |
|---|---|
| U1 | Unwrapping a DfuSe file gives exactly the image inside or a refusal. No call crashes or runs for ever |
| U2 | The stores to the outer memory are whole aligned words, each once, rising, without a gap, inside the area, and hold exactly the image, however the file was cut into pieces |
| U3 | The headline. If the updater asks for an installation, then the whole image was stored and read back, its digest has a signature by a known key, its header allows this device, its length is right, a developer image does not lock older ones out, the PIN was accepted, the core received confirmation for the checked image, and the start is a distance and not an address |
| U4 | Each login requires a fresh call with both PIN parts after agreement or a wrong answer. With fewer than eight attempts reported, that entry must immediately follow a separate `use_one` call |

One thing is assumed about signatures, as a hypothesis: the verifier accepts exactly what the equation of
ECDSA accepts. Tests compare the one used, `libsecp256k1`, with HACL\* and `k256`. The theorems do not
cover the pages, the reading of the card's file system, the hardware crate, the boot program and the chip.

U4 proves the order of calls. It cannot establish who made them or whether anyone saw a page.
The device pages ask before each of the last seven attempts. The trial USB session has no
command for that consent. When seven or fewer remain, agreement and PIN reports direct the
user to the device, including the wrong PIN that takes the count from eight to seven.

## Evidence

The [session tests](../updater/tests/flow.rs) use a fake machine. They check the device prompt
after wrong PINs and send a complete image over the cable with attempts starting at 13, 7 and 1.
The sender stops at 7, 7 and 1 respectively. Sending every command byte followed by a PIN report
does not lower those counts. This exercises the USB protocol outside the proof.

The unit comes from the soldering line through the official firmware's own tests and menus, with a PIN.

| | In the emulator, with the vendor's boot program and firmware 1.5.3Q |
|---|---|
| J1 | The official firmware installs the trial image from a card by its menus, the trial image installs the official one. The same PIN works, and the 1,175,552 bytes in the flash are those of the published file |
| J2 | The same way back over USB, without display, keys and card |
| J3 | Trial, signer and trial image over each other, then the official one |
| J4 | The normal part panics, hangs, overflows its stack, or shows nothing. The updater comes back each time and says so, and the way back works |
| J5 | Of 15 power cuts, 7 required the card. Six interrupted the first 256 KB. At 1.7 seconds the boot program was still rewriting the rest of the official image. In all seven cases the flash held no complete image. **The upper slot needs the card with the file being installed.** Another good file was refused |
| J6 | 64 bad files (cut off, 50 changed bits, wrong board, key, length, parts), and no card, an empty one, one without a format, one pulled out, a wrong PIN. Each has its message, no byte of the flash changes, and a good file is still installed afterwards. A unit without a PIN gets one first |
| Blind spots | The emulator was changed to note what its outer memory forgives. Our longest use of the memory is 284 cycles of 960 allowed, with 428 between two. A test runs the store code against a memory that loses data as the real one does |
| Faults | 196 of 196 caught by a proof or the compiler, 30 of them new. Five more are in what no proof sees: watchdog left on, no pauses, stores of bytes, an address for a distance, no mark for a failed start. The journeys see all five, and open the updater by Cancel for that. The full gate runs three of them, `journeys.sh all` the rest |
| Images | The same bytes from two folders. The signer image has no USB address in it, the trial image has 16 |

Reading and checking the official file takes 6 seconds of the device's time, the PIN 7, the installation 2.4.

## What the firmware relies on

The table with every fact about the device is in [the newest report](../REPORT.md).

Where the emulator and the data sheets differ, the firmware follows the data sheets. The emulator forgives
every rule of the outer memory and does not wait for it. It writes the first 256 KB of flash in 0.3 seconds.
The vendor's boot program then rewrites the rest of the official image, even where the bytes already
match. A power cut 1.7 seconds into installation still left the emulator asking for the same file on
a card in the upper slot. A real chip can take longer.

## Size of the original updater build

| | Code and constants | Largest frame | Deepest stack | Variables |
|---|---|---|---|---|
| Signer image | 73,948 bytes, limit 128 KB | 3,616, limit 4,096 | 8.8 KB of 64 | 38.7 KB |
| Trial image | 79,864 bytes | 3,144 | 12.2 KB | 38.7 KB |

There is no heap. All unsafe code is in `q/`: 14 places with 65 lines, of 1,726.

New lines: 673 of Rust in the core and 4,221 around it, 310 of specification and meaning, 154 of theorems,
1,639 of proofs, 550 of host tests, and 1,225 for the journeys with 300 of changes to the emulator.
