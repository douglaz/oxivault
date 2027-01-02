# The signer on the Specter DIY board (STM32F469I-DISCO)

The program of the Q, with its proven core unchanged, runs on this board by touch: words, a payment from the card or
the scanner, every page, *Sign*, and the signed file on the card or as QR codes. `signer.bin` is that, and `trial.bin`
tests the hardware. **Verdict: pass with limits.** Everything below ran in an emulator (Renode 1.17.1 with models of
our own for the glass, touch, scanner, watchdog and card), and nothing on a real board. [How to begin on
one](first-specter.md).

`sh signer/scripts/full.sh disco` builds both images twice, compares them, and runs every journey on the OTM8009A or the
NT35510 glass. The journeys touch what they find in the pixels of the panel.

## What was shown

This table records the original P2WPKH journeys. See also the [Taproot and mixed payments](taproot-report.md)
and [lock checks](core-report.md#lock-checks).

| | |
|---|---|
| Words to signed file | By card and by QR codes, on both kinds of glass. Files and page texts equal those of the command line. |
| Bitcoin Core | Four payments on a private chain, one for each way there and back, mined. |
| Pages | Each kind of page, a file with 64 outputs, 64 files in the list: read back from the pixels, and looked at. |
| QR codes | Mixed order and repeats, up to 156,100 bytes in 83 codes. ZBar and BBQr's reference program read what the board shows. The scanner was absent, at another speed, slow, garbled, new from the factory, and as Specter leaves it. |
| Refusals | Dishonest amount, missing previous transaction for P2WPKH, another wallet, broken, too large; no card, no file, no FAT format. Nothing is signed. |
| Card | Pulled at 15 points of writing, and the power cut at 15. The new file is whole or not there, and the others stay. |
| Touch | Two fingers, sliding on and off, a light finger, 1 to 12 ms, one that stays over a new page, touches during the work. None signs, skips a page or types twice. |
| 100 payments | Without a restart. The stack that was used stays at 31,144 bytes. |
| Words by code | Words from a scanned code, a payment code refused there, and a words code refused as payment and as list. All parts of the code of new words, read from the glass, put together and read by ZBar and by the board. The check of a backup with the same words, one other word, and another passphrase. |
| Faults | 19 deliberate ones in the signer and 18 in the trial, all caught by the journey that is meant for them. |

Specter's own release 1.10.5 runs on the same model with both kinds of glass. On the NT35510 it was taken past its PIN,
and left the scanner with the same settings as we do. It comes back after the trial and after the signer.

**Limits.** The letters of a review are 2.4 x 5.2 mm, half as large again as in the trial, but smaller than the 3.0 x 6.5 mm
of the Q. The words are shown while they are typed, not masked. The scanner's text for *It does not answer* speaks of a
switch, which this board has not: pull the cable. How a camera reads the glass, and how a finger feels it, is not shown.

## Memory and secrets

**Never type real words on this board.** There is no procedure for real words yet.
With the memory lock open, a computer connected to the ST-LINK plug can replace the program
and may read memory. The signer is then no longer separate from that computer.
The published test words put no real money at risk.

| Memory | What is there | Bytes |
|---|---|---|
| Inner, 64 KB for the core only | The stack: words, passphrase, seed, keys. At most 31,144 bytes were used, the limit is two thirds | 65,536 |
| Inner, 320 KB | The file under review (160 KB, as on the Q), the list of files, public keys, signatures, codes | 200,149 |
| Outer, 16 MB | The picture, and the parts that are scanned or the signed file | 768,000 + 263,456 |

The whole memory, the flash and the card were searched for the words, the passphrase, the seed, and the private keys and
chain codes on the way to the payment.

| When | Found |
|---|---|
| While the words are typed, or shown after a scan | The words, in the stack and in the picture |
| While the code of new words is drawn | The words in the stack. Their code in the variables and in the picture |
| From then to *Forget the words*, before and after signing | Private keys and chain codes in the stack. No words, and nothing outside the chip |
| After *Forget the words*, *Switch off*, five minutes, or *Cancel* before the wallet is open | Nothing, also not the text that the scanner gave |
| After a crash or a program that hangs | Nothing at the first page, 1 s or 5 s later. The start overwrites all memory first |

*Switch off* starts the board again, so the same start overwrites everything, and then stays on its last page. What the
glass itself keeps in its controller after a picture is replaced, and what memory keeps without power, is not known.

The largest frame of our own is 3,480 bytes. There is no heap. `unsafe` stands in 10 places with 12 lines of `disco/`, with 73 lines of
assembler for the start, and in 2 of `q/src/lend.rs`, which both devices share. `specter/`, `touch/` and `card/` forbid it.

## Time

The emulator counts instructions. On the Q the same work took about 1.6 cycles for each, and with slower memory it may be 3.

| | Million instructions | Seconds at 168 MHz |
|---|---|---|
| Making the keys | 83 | 0.8 to 1.5 |
| Checking, signing: 2 inputs, 517 bytes | 28, 35 | 0.3 to 0.5, 0.3 to 0.6 |
| Checking, signing: 20 inputs | 123, 247 | 1.2 to 2.2, 2.4 to 4.4 |
| Checking, signing: 64 inputs, 64 outputs | 369, 852 | 3.5 to 6.6, 8.1 to 15.2 |
| Checking, signing: 156,100 bytes, 5 inputs | 63, 96 | 0.6 to 1.1, 0.9 to 1.7 |

The scanner is asked again 0.1 s after each code. While waiting for its answer, the board still checks for touches and
counts time toward the five-minute lock. *Stop* leaves the scan immediately. If the scanner stops answering requests,
the board shows *The scanner*, then returns to the wallet menu when the notice is dismissed. A new scan tries the
connection again. At 115,200 bits per second a code of 3,800 letters takes a third of a second on the line. The codes on
the way out change twice a second, or by hand.

The watchdog waits at least 2.7 s. The longest time without food is 0.44 s in instructions for
an honest file, and 0.59 s for one that was made to be slow, so 1.8 s at worst.

## The signer cannot write the flash

There is no USB code. The start sets the flash's wait states and caches once. Then the memory protection refuses every
write to the flash, its registers and the option bytes, and every instruction outside the flash. A fault that tries it
ends in a crash with the protection, and in an error of the model without. Erasing, the lock and the programmer
need a real board.

## Hardware facts

In the order in which a person would see a mistake. ST: its reference manual RM0386, the data sheet, UM1932 for the
board, and its drivers, which run on real boards, as Specter does. No fact was tried on a board by us.

| Fact | Basis | If wrong |
|---|---|---|
| The programmer writes to `0x08000000`. Memory: 320 KB at `0x20000000`, 64 KB at `0x10000000` for the core only | ST, Specter | Dark glass |
| 16 MHz inner clock, 168 MHz for the core, 5 wait states, caches and prefetch on, `PLLR` 2 (0 and 1 are wrong). 48 MHz for card and generator. The glass uses the board's 8 MHz | ST. Older boards with another crystal: not checked | Starts again and again; no card |
| The watchdog runs on a clock of 17 to 47 kHz, which it starts itself, before anything waits | ST | Starts again during work |
| 32-bit outer memory at `0xC0000000`, refresh 1292. The core takes it for a device by default and refuses words at odd addresses, so the protection unit calls it normal memory without cache. The emulator does not show this mistake | ST and Arm. No driver that we read does this: a mistake here has no example | A crash when the first code is scanned |
| `PH7` resets the glass, open drain for the OTM8009A. Questions: `DB` (`80` is the NT35510), `DA` (`40` is the OTM8009A), then `A1`. Silence to all means OTM8009A. A second reset, then the set-up of ST | ST, Specter | Dark or broken picture |
| Touch at `2A` or `38`. One answer is enough, whatever the ID (`11`, `CD`, `D8`). More than 2 fingers reported means none | ST, Specter | *The touch screen* page, or marks at the wrong place |
| Card: `PG2`, one data line, waits for the end of programming | ST | *The card*; no file is lost |
| Scanner GM65 at `PG14`, `PG9`, at 9600, 57,600 or 115,200. We set output, mode, time limit, pauses and QR codes for the session, and do not save them | Specter's driver | *It does not answer*, or no code is read. The card does everything |
| The generator tells its own faults. It only blinds the curve library | ST | No blinding, nothing else |
| The cause of a reset is in the backup memory, and in `RCC_CSR` for the watchdog | ST | *Started again* is missing |

Where the emulator's own parts were wrong, ours follow the manual: the watchdog's flag, a timer at 168 MHz, the card's
answer to `CMD8`, the end of a DMA2D transfer, and the error of I2C that stays until it is cleared.
