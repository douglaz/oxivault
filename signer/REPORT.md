# Report: the signer on the Coldcard Q

**Verdict: Pass with limits.** The proven signer is the normal part of the firmware. On an emulated Q behind the vendor's real
boot program it takes the words, a file from the card or from QR codes, shows every page, signs after the approval,
and gives the file back on the card or as codes. Its files equal those of the simulator and of the command line
byte for byte, and Bitcoin Core mined four of them. The way back to the official firmware works from every place, also
after a crash or a hang. **Nothing has run on a device yet.** The limits:

- An emulator shows no timing, no electricity, and none of its authors' mistakes. The table below has every fact
  that the firmware relies on. A mistake in the first ones costs a try. Only the last one can cost a device.
- What is new here is tested and not proven: the scanner, the writing on the card, switching off, the wiping.
- A file from the card has at most 160 KB, because everything secret stays inside the chip. The device says so.
- One frame is above the limit of 4 KB: 5,688 bytes in HACL\*'s verifier, whose files are unchanged. The most
  that was ever used of the stack is 33,064 of its 65,536 bytes.

The reports before this one: [the way back](docs/updater-report.md) and [the signing core](docs/core-report.md). The core now also checks lock times.
After it came the attacks with [damaged and hostile input](docs/hostile-input-report.md), and every journey ran again.

## Evidence

The table records the original P2WPKH journeys and fault counts. The [Taproot report](docs/taproot-report.md)
adds all-Taproot and mixed payments. The [core report](docs/core-report.md#lock-checks) covers lock times.

| | On the emulated device, with the original images |
|---|---|
| S1 | The official firmware installs the trial image, that one the signer, the signer signs from the card, and its page *Update* brings the official firmware back, byte for byte as published |
| S2 | Bitcoin Core makes four payments, with 1 to 3 inputs. The device signs them, from card and codes to card and codes, and Core mines them |
| S3 | A series of codes, last part first and one part twice. The codes that the device shows were read from pictures of its display by ZBar and joined by BBQr's reference program. The scanner was at five speeds, late, silent, garbled, broken off, and slow |
| S4 | 19 scripts run in the simulator and on the device. Whenever the simulator waits, the device must show the same picture, point by point: every kind of page |
| S5 | A false amount, a P2WPKH file without the previous transaction, another wallet's file, one that is too large, two broken ones. Each has its message, and no file appears |
| S6 | See below |
| S7 | The card pulled out, and the power cut, before the first block, in the middle of one, between any of the last eight, and after them: 15 points each. The other files stay, and the new one is there as a whole or not at all. A card that keeps one byte wrong never gives *Saved*. On the host, 13,640 torn writes, with and without old bytes behind the end of the folder, each once as the last one and once on a card that works on |
| S8 | From typing the words, reviewing, scanning, signing and the middle of writing, by switching off and holding Cancel, by a crash in each, and by a hang: the updater comes, nothing secret is left, and it installs the official firmware. The updater itself, stopped by a fault with its stack used up, starts again |
| S9 | 200 payments one after the other without a new start, with 1 to 4 inputs, some taken back or approved too early. Each page and each file is that of the simulator, and the stack that was used does not grow |
| S10 | The digits of a SeedQR before the scanner lead to the wallet of its words, each page as in the simulator. All 25 or 36 parts of the code of new words are read from the display and put together. ZBar reads the digits of the same words there, and the Q takes them. The check of a backup with the same words, one other word, and another passphrase |
| Faults | 196 of 196 caught by the proofs or the compiler, and all 19 in what no proof sees, 14 of them new: a lost page, a key that counts twice, a file written over, outer memory, no wiping, a watchdog fed by waiting, no reading back, the name before the content, torn codes, a missing speed, an endless wait, a failed generator, one that is left off, secrets left on the stack |

**Secrets (S6).** Searched for eight bytes in a row of the words, the seed and each private key, in four orders, and for the
passphrase, in the inner memory, the outer one, the whole flash, the registers that survive a reset, and the card.

| When | Where a secret is |
|---|---|
| A wallet is open, also after signing and saving | Private keys and chain codes in the inner memory, in the wallet and on the stack below it. No words, no passphrase, no seed |
| After *Forget the words*, or five minutes without a new key press, including while the scanner sends unreadable codes | Nowhere |
| While words from a code are shown, the last part of a code is drawn, or a backup is checked, then five quiet minutes, a power cut or a crash | Nowhere, also not the digits, the entropy or the squares |
| The first page of the updater, asked for from the wallet or after a crash | Nowhere |
| Switched off, on a cable or on batteries | Nowhere. On a cable all of the inner memory is zero |

*Switch off* turns the display dark and wipes the memory. On batteries the boot program then drives the wire that
cuts the power. It waits for a word from the generator of random numbers first, so our program starts the generator
right before, whatever ran until then. The journeys look at the wire after switching off from the wallet, from the
trial image, from the updater by the power button, and with a generator that calls its own words bad. **If the generator
gives no word at all, the power stays on.** The user sees a dark display. After 4 seconds the watchdog resets the
chip, from the updater too. If the generator still gives nothing, the boot program waits for it at that start as well,
so the display stays dark, with nothing secret in the memory, until the batteries are empty. Only holding the power
button for 5 seconds helps then.

On a cable the boot program would only wait for the watchdog. There our
program stays with a dark display and an empty memory, feeds the watchdog, and starts again when the button is
pressed. It stayed off for as long as the journey looked, 12 seconds.

**Random numbers** only blind the curve library. If the generator finds a fault in itself, the signer signs without. The
signed files are the same with and without, so no signature depends on them.

## Time on the device

Counted in the emulator, which waits for no flash. The chip reads its flash with 5 wait states behind a cache of 1 KB. With
the cache it is near the first number, without any help of it at three times that.

| | Cycles | At 120 MHz |
|---|---|---|
| Making the keys, from the last key to the wallet's page | 129 million | 1.1 to 3.2 s |
| Reading and checking a file with 2 inputs | 42 million | 0.4 to 1.1 s |
| Signing it | 58 million | 0.5 to 1.5 s |
| Reading and checking a file with 20 inputs | 198 million | 1.7 to 5 s |
| Signing it | 443 million | 3.7 to 11 s |
| Reading and checking the largest one, 64 inputs and 64 outputs | 602 million | 5 to 15 s |
| Signing it | 1,528 million | 13 to 38 s |
| Reading and checking a file of 156 KB, with large previous transactions | 92 million | 0.8 to 2.3 s |

While it works, a page says at what. The watchdog has 4 s, and gets food only for a block of the card, a finished piece of
work or a new page. The longest time without was 936 ms for honest files, and 1.6 s for
[the worst file](docs/hostile-input-report.md#findings) that the signer takes.

## Size

| | Limit | Signer | Trial |
|---|---|---|---|
| Code and constants | 512 KB | 203,380 bytes | 96,376 bytes |
| Variables, no heap | 632 KB inside the chip | 500,992 bytes | 42,992 bytes |
| Largest frame of our own | 4,096 bytes | 3,648 bytes | 3,328 bytes |
| Stack ever used. There are 65,536 bytes, and the journeys fail above two thirds | 43,690 bytes | 33,064 bytes | not measured |

Everything `unsafe` that touches the hardware is in the crate `q`: 19 places with 115 lines of code. Outside there are three
of one expression each: the call of HACL\*'s verifier, the wiping of a secret, and an empty unpacker for the codes.
New are about 2,800 lines of Rust, 50 for the proofs, 1,400 for the journeys and 900 for the tests on the host.

## What the firmware relies on

In the order in which a real device would show a mistake. **Q**: whether the source says that a real Q
confirmed it. Sources: *CC* CatCard's documents and drivers, *WL* the emulator's documents and model, *RM*
ST's RM0432, *DS* the part's data sheet, *EM* seen here in the emulator with the official programs. Facts with * are new.

| Fact | Source | Q | If it is wrong |
|---|---|---|---|
| The image starts at `0x08020000`, its header is at `0x3F80`, the published developer key is number 0 | CC, WL, EM | yes | The official firmware refuses our file. Nothing happens |
| A device with a bag number shows a long warning at every start of a developer image | EM | no | Only the wait is another |
| Crystal 8 MHz, core at 120 MHz, set by the boot program | CC | yes | Read from the registers. An unknown setting makes waits longer, never shorter |
| The boot program has set the display up, and it must not be reset. SPI1, `PE5` high keeps the second chip off, `PE3` is the light | CC | yes | Dark display. The keys work on. The trial image still has USB |
| Keys: rows `PD7`-`PD12`, columns `PB0`-`2`, `5`, `8`-`10`, `PD13`-`15` | CC | digits, Enter, Delete | No way through the pages. The trial image still has USB |
| A column follows its row within 10 µs | CC waits 1.7 µs | yes | Wrong or lost keys, shown by the test page |
| * The three inner memories follow each other, 640 KB from `0x20000000`, and need no clock of their own. The last 8 KB are the boot program's | RM, EM | no | The signer stops at its first page, and the updater comes. That one uses only the first memory |
| Backup register 0 keeps its value through a reset, and the boot program leaves it alone | RM, EM | no | The updater does not come by itself after a failure. Cancel at the start still opens it |
| The independent watchdog resets the chip, 4 s | RM, EM | no | After a hang, hold the power button, then Cancel |
| The power button joins `PB12` to the ground. Held for 5 s it switches off without the program | CC | no | Off only that way, or without batteries |
| * Low on `PE7` means batteries, or on `PC1` for boards older than revision D, which leave `PC3` open | CC | no | *Switch off* does nothing on batteries but a dark display. Hold the button for 5 s |
| * Call 3 with method 3 drives `PC0` high, which cuts the power on batteries. For that it needs the generator of random numbers, which this program starts before the call. On a cable it would only wait, and the watchdog start the device again, so there this program waits | EM, CC | no | The same |
| 48 MHz from HSI48, without tuning by the USB signal | CC | yes | The trial image has no USB, and no card is read |
| USB: `PA11`, `PA12`, supply bit in `PWR_CR2`, no VBUS pin. A Mac may need the power switched off once | CC | yes | No way back over USB. The card is the other |
| Card: SDMMC1, upper slot with `PC13` low, present when `PD3` is low, FIFO at `0x80` | CC, RM | the slot, once; one page of CC still says no | No way back from the card. The trial image still has USB |
| * The scanner: a module at USART2, `PA2` and `PA3`, reset at `PE0`. 9600 bits per second at first, then 57,600. The commands are known without a public data sheet | CC, WL | pins and commands with CC's driver | *The scanner does not answer*, after 10 seconds at most. The card does all the same |
| * It goes on reading after a text, and sends no more than the program can take while a page is drawn | WL | no | *Not readable*, and the code has to be shown again |
| * It sleeps when nobody reads. From the start of the device until the first use it may be awake | WL | no | The batteries last shorter |
| * Writing: one block for each command, by the FIFO, and then `D0` low while the card is busy | CC, RM | on an older model | *The file could not be written*. QR codes are the other way |
| * A block that is being written when the power fails is old, new or a mix, and no other block changes | nobody promises it | no | A card in a bad state. The device never writes over a file, so the unsigned one is still where it came from |
| * The generator of random numbers has the clock of 48 MHz too, and says so when it fails | RM | no | The curve library works without blinding. Nothing else depends on it |
| Outer memory: 8 MB at `0x90000000`, joined by the boot program | CC | yes | The check after storing fails. Nothing is installed |
| It takes only whole aligned words, no reads between stores, a pause within 8 µs | CC, DS | yes | The same |
| Door of the boot program from the table at `0x08000040`, calls 18 and 3, the structure of 70 words | CC, WL | yes | The PIN is not taken. Nothing is installed |
| The boot program waits by the system timer, which must run | EM | no | The PIN call hangs, as it did here before `tick` |
| 13 attempts, and -112 is a wrong PIN | CC, EM | yes | A wrong number on the page |
| Method 7 takes the distance from the start of the outer memory, and the length | CC, EM | yes | The boot program refuses. Nothing is changed |
| No watchdog may run during an installation | WL | no | A reset in the middle, and then the card, as after a power cut |
| Without a PIN no installation. Method 3 sets the first one | CC, EM | no | A unit without a PIN stays with our image until it has one |
| After a power cut the boot program takes the same image from a card in the upper slot | CC, EM | no | **The device is lost.** This is the one fact without a second way |

Where the emulator and the data sheets differ, the firmware follows the data sheets. The emulator forgives
every rule of the outer memory and does not wait for it. It writes the first 256 KB of flash in 0.3 seconds.
The vendor's boot program then rewrites the rest of the official image, even where the bytes already
match. A power cut 1.7 seconds into installation still left the emulator asking for the same file on
a card in the upper slot. A real chip can take longer.
