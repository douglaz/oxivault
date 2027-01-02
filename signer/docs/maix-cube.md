# Sipeed Maix Cube hardware notes

These notes cover the Maix Cube 2757 schematic and the `maixpy_cube` build of Krux.
The Cube was not tested on hardware.

## Hardware facts

| Fact | Source | Used on boards | If wrong |
|---|---|---|---|
| Two RV64IMAFDC harts. The K210 uses RISC-V privileged specification 1.9.1. Renode's stock K210 description selects 1.10. | [Canaan K210 datasheet](https://dl.sipeed.com/fileList/MAIX/SDK/Document/kendryte_datasheet_20181011163248_en.pdf), [Linux K210 device tree](https://github.com/torvalds/linux/blob/v6.12/arch/riscv/boot/dts/canaan/k210.dtsi) | Linux uses the K210 with address translation disabled | Illegal instruction or an interrupt that never arrives |
| 6 MiB general SRAM at `0x80000000` and 2 MiB AI SRAM at `0x80600000`, with uncached aliases at `0x40000000` and `0x40600000`. The board has a 16 MiB GD25LQ128 SPI flash. | Canaan and the [Sipeed Cube datasheet, pp. 2–4](https://dl.sipeed.com/fileList/MAIX/HDK/Sipeed-Maix-Cube/ProductSpecification/Sipeed%20Maix%20Cube%20Datasheet%20V1.0.pdf) | The Canaan SDK and MaixPy use both address ranges | Dark screen or a restart during startup |
| The flash entry at offset zero has an encryption flag, a little-endian length, the program and a SHA-256 checksum. The mask ROM loads the program at `0x80000000`. Krux's first stage starts on both harts and uses the SPI3 XIP window at `0x54000000` to copy the second stage. | [Kflash](https://github.com/kendryte/kflash.py), [Krux's Kboot first stage](https://github.com/selfcustody/Kboot/blob/66d7848d1c31f5defc9197fadb7eca503d7f9b98/src/bootloader_lo/main.c) | Kflash writes the format and Kboot ships with Krux | Dark screen; the first or second stage fails to start |
| In the inferred ROM handoff, the 26 MHz crystal feeds PLL0 at 780 MHz. ACLK uses PLL0 / 2, or 390 MHz. The trial reads the source and divider and leaves them as it found them. | [Canaan SDK clock driver](https://github.com/kendryte/kendryte-standalone-sdk/blob/develop/lib/drivers/sysctl.c), [Linux K210 clock driver](https://github.com/torvalds/linux/blob/v6.12/drivers/clk/clk-k210.c), [rsemu handoff notes](https://github.com/rsemu/rsemu-dev-k210/blob/bd5ee224c73ea99c601f89fc42df08cc429997fe/src/sysctl.rs) | The SDK and Linux agree on the initial core rate. The emulator uses the documented clock tree and the inferred ROM register values. | Wrong waits, boot failure or a restart |
| `mtime` counts ACLK / 50, or 7.8 MHz at the handoff. The trial derives display waits, a 20 ms debounce and driver deadlines from it. | [Canaan CLINT driver](https://github.com/kendryte/kendryte-standalone-sdk/blob/develop/lib/drivers/clint.c), [OpenSBI K210 platform](https://github.com/riscv-software-src/opensbi/blob/v1.4/platform/kendryte/k210/platform.c), Linux K210 device tree | The SDK and OpenSBI derive the timer from the core clock | A short press counts or the display starts at the wrong time |
| WDT0 uses the crystal divided by twice one plus the SYSCTL threshold. The trial sets the threshold to zero and selects TOP 9 at 26 MHz. Its reset window is 2²⁵ ticks at 13 MHz, about 2.581 s. | Canaan datasheet §3.13, Canaan SDK clock driver, [Linux DW watchdog driver](https://github.com/torvalds/linux/blob/v6.12/drivers/watchdog/dw_wdt.c) | Canaan SDK and Linux | A stalled driver hangs or the trial restarts during work |
| The nominal K210 core rail is 0.9 V. The trial retains the board voltage and the 390 MHz handoff speed, within the K210's listed 400 MHz operating frequency. | Canaan datasheet §§2.3, 3.1 and 4 | The Cube supplies the core rail before the program runs | Unreliable boot or resets |
| SPI0 and SPI1 derive their clocks from PLL0 and their SYSCTL and SSI dividers. The trial targets at most 15 MHz for the panel, 350 kHz during card initialization and 12 MHz for card data. | Canaan SDK clock and SPI drivers | The SDK and MaixPy set these clocks from the same tree | Dark display, card initialization failure or corrupt transfers |
| ST7789V, 240 by 240, 8-bit MCU bus. SPI0 in octal mode drives the eight LCD data lines. IO36 is CS, IO37 reset, IO38 D/C, IO39 WR. IO17 and IO32 are backlight signals. | [Sipeed 2757 schematic](https://dl.sipeed.com/fileList/MAIX/HDK/Sipeed-Maix-Cube/Maix-Cube-2757/Maix-Cube-2757%28Schematic%29.pdf), Cube datasheet, [Krux MaixPy Cube pinout](https://github.com/selfcustody/MaixPy/blob/f8e401ba757cf69a4c0c313b5afc2504b1a92380/components/boards/config/cube.config.json) | MaixPy and Krux | Dark, reversed or miscoloured picture |
| KEY1 and KEY2 use IO10 and IO11 with active-low contacts. IO16 is BOOT. The Cube has a separate PMU power switch. | 2757 schematic and MaixPy Cube pinout | MaixPy and Krux | A press has no effect or invokes the wrong action |
| The card socket uses IO26 MISO, IO27 clock, IO28 MOSI and IO29 CS. SPI function numbers in the pin matrix are independent of the schematic's net labels. | 2757 schematic and MaixPy Cube pinout | MaixPy | No card or failed file read |
| AXP173, address `0x34` on IO30 SCL and IO31 SDA. The PMU shares a physical I2C bus with the audio codec. | 2757 schematic and [Sipeed Cube guide](https://wiki.sipeed.com/hardware/en/maix/maixpy_develop_kit_board/maix_cube.html) | MaixPy | No battery reading or a dark screen |
| The OV7740 camera uses the DVP and SCCB. IO40 is SDA, 41 SCL, 42 reset, 43 VSYNC, 44 PWDN, 45 HSYNC, 46 XCLK, 47 PCLK. The chip has own pins for DVP D0–D7 and for the LCD's data, and the nets are separate. One bit (`spi_dvp_data_enable`) lets both through. | 2757 schematic, Cube datasheet, MaixPy Cube pinout, [Canaan SDK, sysctl.h](https://github.com/kendryte/kendryte-standalone-sdk/blob/develop/lib/drivers/include/sysctl.h) | MaixPy | Camera missing or no QR read |
| USB-C connects to a CH552T serial/programming bridge in the 2757 schematic. | 2757 schematic | Sipeed factory board | No serial boot or programming interface |

## Reference release

[Krux v26.11.0](https://github.com/selfcustody/krux/releases/tag/v26.11.0), `krux-v26.11.0.zip`,
SHA-256 `e0227a8b692be28d9c906e3caa5ff700054e38ed1307c4c8cb95be4f39b1926a`.
The `maixpy_cube/kboot.kfpkg` inside it has SHA-256
`3a435353e05ed37b906c3ce3cf84c1ac292ab7bf3773a3b5226d19226481e7f3`.
`SHA256SUMS.sig` verifies against [Krux's published selfcustody.pem](https://github.com/selfcustody/krux/blob/v26.11.0/selfcustody.pem)
(DER public-key SHA-256 `a4d49415dadb858e7211e0668586d79227986f54183b32f62ab1ae61b4a3a8d5`).
The maintainer's signature in `SHA256SUMS.asc` verifies with fingerprint
`6DC76DC81B5C35D7F432712945D7F41053AF05F3` from [the maintainer's GitHub profile](https://github.com/jdlcdl.gpg).
The profile and the release are the provenance for that key.

## Running the checks

Run `sh signer/scripts/emulator.sh cube` to put the release files in
`signer/.deps/krux-v26.11.0`. The script checks the pinned archive and project
key digests and verifies the project signature. `sh signer/scripts/full.sh cube`
checks the cached release again before booting it and can populate a missing
cache. A clean clone can reuse a copy of `signer/.deps`. Run
`sh signer/scripts/quick.sh cube` for Clippy and the linked-image audit.

The plain-image loader checks the length and checksum, then puts the first
program in SRAM. Both harts enter Kboot on the first start. Kboot still reads
its second stage and MaixPy through SPI3 and checks the application hash with
the K210 SHA-256 peripheral. The mask ROM's serial-programming mode is outside
this check.

**Startup memory.** Both images put their program, variables and stack in general SRAM. Startup clears the area behind
the program through the data cache up to `0x80600000`, where the accelerator bank starts. The accelerator SRAM requires
PLL1. The datasheet describes the ROM loader and gives no PLL1 handoff guarantee. Linux enables PLL1 before using that
bank, and the published inferred handoff leaves PLL1 and PLL2 powered down. The images leave the bank alone. The signer
puts the general-SRAM wipe past the cache at startup. [Canaan datasheet, §§3.4.2 and 3.20](https://dl.sipeed.com/fileList/MAIX/SDK/Document/kendryte_datasheet_20181011163248_en.pdf),
[Linux early clock setup](https://github.com/torvalds/linux/blob/v6.12/drivers/clk/clk-k210.c#L998-L1010),
[inferred ROM state](https://github.com/rsemu/rsemu-dev-k210/blob/bd5ee224c73ea99c601f89fc42df08cc429997fe/src/sysctl.rs#L78-L92),
[linker script](../cube/link.x).

The trial starts its watchdog before opening the display. Hart 1 parks in `wfi`. The trial has no secrets and leaves
cache write-back to the chip. Only the panel and card carry output. The linked-image audit checks the stack frames and
looks for SPI3, OTP and UART addresses. The trial's MMIO store checks its destination against the
board's peripheral ranges. Neither check covers arbitrary machine code that
might be installed over the cable.

## The signer

`signer.bin` has the program of the other devices and the [pages for three buttons](../buttons/). It reads and writes
the card, or takes and shows it as QR codes. It stores nothing on the Cube.

**Card transfers.** The driver checks the CRC16 on every 512-byte block it reads. A mismatch is a card error. On writes
the driver sends the block's CRC16. Both directions use polynomial `0x1021` and an initial value of zero. The card stays
in its default SPI CRC mode, so older cards do not have to accept CMD59.

**Buttons.** The row that signs or approves is never the marked one. It lies above the mark, and asks once more with the
mark on *Not yet*. So it takes Previous, Enter, Next and Enter. Whoever presses only two of the three buttons, in
whatever order, approves nothing. Only Previous and Next repeat when they are held. Repeats move through choices or
review pages. The five-minute idle timer starts again on a fresh press. During a long review, lift and press Next again
before five minutes have passed to continue. A button already down when work ends does not count as a fresh press.

**The camera.** [`camera.rs`](../cube/src/camera.rs) gives the OV7740 its power and clock when a page for scanning opens,
and takes both away on every way out: the last code, *Enter*, a refusal, a camera that falls silent, five quiet
minutes, a crash and a restart. The sensor sends 640 x 480 dots, of which the reader gets the 480 x 480 in the middle. One picture
at a time goes to the memory:

- *The panel and the camera take turns.* They have data lines of their own and one enable bit in common, so they could
  work at once. They do not: the port gets one picture and stops, and the panel is painted after that. The emulator
  counts what the panel gets during a picture. It is nothing in every journey.
- *Every wait has an end.* A camera that does not say what it is, or sends no picture for 0.2 s, leads to *The camera
  does not answer*. The card still works then.
- *Pictures stay in the chip.* The last one lies in 614,400 bytes behind the program's variables (`__picture` in
  [`link.x`](../cube/link.x)), where only the camera's port writes. The reader keeps its copy in black and white. Both
  hold what was before the camera and nothing else, and both are zeros after every way out. None goes to the card or the
  serial line.
- *What a code says comes from a stranger.* The reader stands outside the proofs, as the scanners of the other devices
  do. It gives a text to the same checks in the core as they do, and can neither sign nor approve. A code of seed words
  is such a text too, and is wiped with the picture as soon as the words are taken.

**The reader of QR codes.** No crate that we found fits: `rqrr`, `quircs` and `rxing` need a heap, and the one without
uses floating point numbers and has little history. [`sight/`](../sight/) is our own, after the published steps of
[quirc](https://github.com/dlbeer/quirc). It is safe Rust with whole numbers, fixed memory, and a limit for every loop.
It reads versions 1 to 40 with digits, letters and bytes, turned any way. Sparrow's largest codes have [version
27](https://github.com/sparrowwallet/sparrow/blob/master/src/main/java/com/sparrowwallet/sparrow/control/QRDensity.java).
[`sight.sh`](../scripts/sight.sh) draws pictures from a fixed seed and gives the same ones to ZBar. Of 80 each up to
version 27, these were right:

| Picture | Our reader | ZBar |
| --- | ---: | ---: |
| Held well | 79 | 79 |
| Turned to any side | 80 | 79 |
| Tilted | 75 | 50 |
| Blurred | 80 | 78 |
| Dim | 80 | 80 |
| Noisy | 77 | 36 |
| Shaded | 80 | 80 |
| Small | 80 | 79 |
| Aside | 80 | 79 |
| Two codes | 74 | 69 |
| Cut | 80 | 80 |
| No code | 80 | 80 |
| **All 960** | **945** | **869** |

*Cut* and *no code* are right if nothing is read. A tilted code is seen from 10 to 30 degrees aside. Larger codes do
worse if they are tilted, blurred or small. **No picture is from a real camera.**

**Pictures in a second.** The same kind of estimate as for the time below. At 3.9 cycles for each instruction, the reader
takes 6.7 pictures of white paper in a second, and 3.7 with a code of version 27. That includes the live picture, and
the waiting for a sensor with 30 pictures in a second.

**Codes on the display** have at most version 13, with three dots for each square. So a signed payment with one input
takes two codes, which change twice in a second until Previous or Next stays at one. ZBar reads them from the panel's
dots.

**Presses.** The twelve test words take 178, or 15 a word, and none more than 20. The average over the whole list
is 17 and the longest way 31. The passphrase `TREZOR` takes 67. From the first page to the wallet it is 246.

**Time.** The emulator counts instructions. The time for one on the chip depends on its caches and pipeline, which
nobody has measured with this program. The core runs at 390 MHz, so the last column takes 1 and 4 cycles for each.

| Payment | Reading and checking | Signing | Both on a chip |
|---|---|---|---|
| 1 input, Taproot | 19 million | 15 million | 0.1 to 0.3 s |
| 2 inputs, SegWit | 18 million | 18 million | 0.1 to 0.4 s |
| 20 inputs, SegWit | 74 million | 108 million | 0.5 to 1.9 s |
| 64 inputs, SegWit | 226 million | 416 million | 1.6 to 6.6 s |
| 64 inputs, Taproot | 336 million | 521 million | 2.2 to 8.8 s |

One signature is about 5 million instructions. The longest time without food for the watchdog is 28 million, which is
at most 0.3 s at 4 cycles. The watchdog bites after 2.58 s. The stack of the largest payments is 13,424 bytes, and
the program wipes 64 KB. The data bus of the panel adds up to 0.06 s for a page, which the emulator does not count.

**Secrets.** They are in the general memory only. The second core sleeps, and the clocks of the DMA, the neural
network's processor, the serial ports and the OTP are off. So is that of the camera when nobody scans. *Forget the
words* and five quiet minutes wipe the variables and the stack. The switching off, a crash and every start, also after the watchdog, wipe all general memory
behind the program. The journeys search both memories, through the cache and past it, the flash, the card and the serial
line for the words, the passphrase, the seed and the keys after 25 of these ends:

| On the display | Left by |
|---|---|
| An open wallet | *Forget*, five quiet minutes, *Switch off* with and without a power chip that obeys, crash, watchdog |
| Typed words | Five quiet minutes, crash, watchdog, reset |
| New words from dice | Five quiet minutes, crash, reset |
| Words from a code, and a part of the code of new words | Five quiet minutes, crash |
| The answer about a backup | *Forget*, *Switch off* |
| The page for scanning | Five quiet minutes, crash, reset. Nothing of the picture is left either |
| An open shared wallet | *Forget*, five quiet minutes, *Switch off* without a power chip that obeys |

The panel is checked by its dots. The model of the SPI keeps nothing but the last words from the card.

**The cache.** A wipe must reach the memory itself, because a restart may lose what is only in the cache.

- *Known:* each core has a data cache of 32 KiB, and the same memory is there twice, through the cache from
  `0x80000000` and past it from `0x40000000` ([Canaan data
  sheet](https://dl.sipeed.com/fileList/MAIX/SDK/Document/kendryte_datasheet_20181011163248_en.pdf), sections 3.1 and
  3.4). Canaan's [DMA driver](https://github.com/kendryte/kendryte-standalone-sdk/blob/develop/lib/drivers/dmac.c) has a
  switch, `FIX_CACHE`, with which it copies whatever the DMA shall read to the second view first.
- *Not known:* when a write reaches the memory, and what a restart does with the cache. We have found no source for it.
- *Assumed:* the worst. A write through the cache may reach the memory at any time or never, and a write past it always
  does. So the end and a crash wipe first through the cache and then past it. The start of the signer, and each page
  after it is shown, copy what the cache has to the same place past it.
- *So:* when a page is on the display, the memory itself has what the program has, and nothing that was wiped before.
- *Shown:* in the emulator, where the two views are separate memories for the signer. They are the same one for Krux
  and the trial. **No chip was tried.**

The copy takes 0.4 million instructions for each page, which itself takes 2 to 4 million. It covers the variables and
64 KB of the stack, and the signer writes nothing else.

**Switching off.** After the memory is wiped, bit 7 of register 32H tells the AXP173 to end its outputs
([datasheet](https://dl.linux-sunxi.org/AXP/AXP173%20Datasheet%20v1.12_cn.pdf)). One of them enables the 5 V of the
module (schematic 2757, net EXTEN). If the power chip does not obey, the last page stays and says so.

**What the chip cannot do.** It has no PIN and no secure element. Holding IO16 low at a reset starts the loader in its
ROM ([ktool](https://github.com/loboris/ktool)), which can
[write, read and run memory](https://github.com/kendryte/kflash.py) over USB. So whoever has the cable can replace the
program, and may read words that are still in the memory, because a restart into the loader starts nothing that wipes
it. IO16 is also *Next*. A crash therefore wipes the memory before it restarts the chip, past the cache too. The
watchdog cannot do that. Closing the loader would mean writing to the OTP, which this program never does. No documented
generator of random numbers means words from dice only and no blinding of the curve library.

## What the checks can show

- The signer signs SegWit, Taproot and mixed payments in the emulator, which Bitcoin Core then mines, and a shared
  wallet with 2 of 3 signers gives the files that Bitcoin Core has accepted from the command line. It refuses 21
  dishonest files, and leaves the card as it was. A card that is pulled at nine places of the save, or a power cut at five,
  leaves the other files whole, and the new file whole or absent.
- The unchanged Krux release shows the disclaimer and login menu, lists the
  card's `KEEP.TXT` and decodes a test QR from the camera. Krux's wallet loader
  rejects the text as an invalid mnemonic.
- The trial shows the board, colors and border, button events, card and power
  status, and the cause of watchdog and crash restarts. It adds `trial.txt`
  after an explicit Enter on the confirmation page. The Krux camera journey shows that the model of the
  camera is right about what Krux needs of it.
- In the clock journey, 195 MHz ACLK halves the `mtime` rate. A 15 ms press
  is ignored and a 40 ms press reaches *Colors and edges*. The planted
  faults select a PLL before lock or divide ACLK by 100 in the firmware.
- The panel keeps its power when the chip restarts. Every trial journey starts
  with the panel in the middle of a command, and the trial clears it with the
  panel's reset line.
- A stalled panel interface leads to one watchdog restart. A card that stays busy after taking a block
  shows *Card did not answer*. A power chip that leaves its I2C
  read pending shows *Power chip silent*.
- The DVP check injects pixels at the sensor. The preview is cropped in
  landscape. Optics, sensor timing, brightness PWM and voltage behaviour
  require a board.

## Card interruption results

The FAT32 fixture is saved once as a control to identify the six block
writes. The matrix repeats the save with an interruption at each of 19
points for both card removal and board power loss. It checks the root
directory and compares both the existing root file and a nested binary
file byte for byte. It also checks that the card's final `trial.txt` is
absent or complete at the expected point. It does not promise that the
volume will need no repair. A read-only `fsck.fat` found differing FAT copies
after the torn primary FAT write and a stale free-cluster count after the
torn directory write.

| Writes | Interruptions | What a reader sees |
|---|---|---|
| Data | Command, argument, token, data, first CRC byte, data response and both sides of busy completion | No `trial.txt` |
| Backup and primary FAT | Data, CRC, busy after persistence and a torn primary FAT sector | No `trial.txt`. Interrupted allocation can leave used clusters or mismatched FAT copies |
| Directory staging and publication | Staged entry, publication CRC, torn prefixes on either side of the short entry and busy after persistence | The file appears whole as soon as the short entry is published |
| FSInfo | Command and busy | The file is whole. A stale free-cluster count can remain |

A pull before the save completes can show *No card* or *Card did not
answer*, depending on whether it interrupts a command or an in-flight data
block.
A pull during the final free-space hint can leave *trial.txt saved*
because the file already passed read-back. Power loss returns to the
power-on page with the card still inserted. The injected programming
window allows a sector to stay old, persist, or take a torn prefix. Actual
card controllers can fail differently, including in unrelated sectors.

## Krux accesses outside the peripheral coverage

Offsets are relative to the listed bases. The startup, card and camera
journeys recorded the following accesses.

| Peripheral | Base | Register offsets |
|---|---|---|
| UART3 | `0x50230000` | `0x00`, `0x04`, `0x08`, `0x0c`, `0xc0` |
| TIMER0 and PWM | `0x502d0000` | `0x00`, `0x08`, `0xb0` |
| TIMER1 and PWM | `0x502e0000` | `0x00`, `0x08` |
| RTC | `0x50460000` | `0x00`, `0x04`, `0x10`, `0x14`, `0x1c`, `0x28` |

The clocked SPI and watchdog checks use virtual time and the programmed
rates. SPI transfers do not model individual edges or analog behaviour.

The K210 documentation lists no random generator intended for this use.
The signer uses deterministic signatures and words from dice. Without an
independent source of random bits it is not blinded, so nothing protects signing
against physical measurements.

See [the first-board guide](first-maix-cube.md) for recovery.
