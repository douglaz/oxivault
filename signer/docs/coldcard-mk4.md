# Coldcard Mk4 hardware for the updater

The table covers the Mk4. The [Coldcard Q table](../REPORT.md#what-the-firmware-relies-on)
records the corresponding Q facts. The firmware below is for the Mk4, with the Q as a separate
build. The sources distinguish documentation, observations on a device, and observations in the
emulator. This work uses only emulated units.

The hardware crate uses the `mk4` feature to select the board wiring, OLED and power handling.
Both boards use the same processor and boot interface, so one crate shares the clock, SPI bus,
card controller, USB, PSRAM, boot calls, watchdog and memory wiping.

| Fact | Source | Certainty | If it is wrong |
|---|---|---|---|
| The STM32L4S5VIT6 boots from an 8 MHz crystal with a 120 MHz core clock. The boot program sets the clock tree. | [WL, Coldcard](https://github.com/rsemu/wltemu/blob/81e78054c0cebae8addd95ab066aec077fd0ce22/docs/wallets/coldcard.md), [ST, RM0432](https://www.st.com/resource/en/reference_manual/rm0432-stm32l4-series-advanced-armbased-32bit-mcus-stmicroelectronics.pdf) | The clock tree is documented and observed in the emulated boot. Shared code reads the configuration. | Delays, USB, card timings or memory refresh can fail. |
| The firmware starts at `0x08020000`. Its 128-byte header starts at offset `0x3f80`, with the signature occupying the last 64 bytes. The plain DfuSe has one element at that address. | [CC, header](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-fwhdr/src/lib.rs), [WL, Coldcard](https://github.com/rsemu/wltemu/blob/81e78054c0cebae8addd95ab066aec077fd0ce22/docs/wallets/coldcard.md), [5.6.3 images](https://github.com/TibaneLabs/coldcard-firmware-archive/tree/main/mk) | Documented and checked in the DfuSe elements of the factory and plain files. The factory also has an element at `0x08000000`. Both files have the same `0x10f000`-byte firmware payload. | The firmware is rejected or the program fails to start. |
| `hw_compat` at header offset 32 is a bit field. Mk4 is `0x08`, Q is `0x10`, Mk5 is `0x20`. The trial image can declare just `0x08`. The official Mk4/Mk5 5.6.3 release declares `0x28`. | [CC, header](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-fwhdr/src/lib.rs), [5.6.3 images](https://github.com/TibaneLabs/coldcard-firmware-archive/tree/main/mk) | Documented. The archived payloads both say `0x28`. | The updater could refuse its own board or pass an image for a different board. |
| Six public keys are known. Key 0 is the published development key and causes a boot warning. Length is 512-byte aligned, at least `0x40000` and at most `0x1e0000` in the boot format. This project's linked code stops before settings at `0x08180000`. | [CC, header](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-fwhdr/src/lib.rs), [CC, board](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-board/src/spec.rs), [Coinkite, custom firmware](https://blog.coinkite.com/build-run-custom-coldcard-firmware/) | Format and link limits are documented. The archived 5.6.3 payload names key 1. | Signature or length checks could refuse legitimate files. An oversized linked image could overwrite settings. |
| SRAM1 is the first 192 KiB at `0x20000000` and holds call buffers. SRAM2 and SRAM3 follow it, for 640 KiB total. The boot program keeps `0x2009e000` through `0x2009ffff`. | [CC, board](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-board/src/spec.rs), [CC, callgate notes](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/docs/CALLGATE-DMA.md), [ST, RM0432](https://www.st.com/resource/en/reference_manual/rm0432-stm32l4-series-advanced-armbased-32bit-mcus-stmicroelectronics.pdf) | The memory map is documented. CatCard reports its Mk4 accepts call buffers at the top of SRAM1. | A boot call could refuse, or linker placement and wiping could damage the boot program's work area. |
| The call entry is the Thumb address from the boot table at `0x08000040`. Call 18 uses a 280-byte PIN attempt record. Subcalls 0, 2 and 3 prepare, log in and set the first PIN. The wrong-PIN result is `-112`. The secure elements are ATECC608B and DS28C36B. | [CC, entry](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-callgate/src/entry.rs), [CC, PIN](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-callgate/src/pin.rs), [CC, ABI](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-callgate/src/abi.rs), [WL, Mk4 board](https://github.com/rsemu/wltemu/blob/81e78054c0cebae8addd95ab066aec077fd0ce22/machines/coldcard-mk4.board) | The shared ABI is documented. The boot program reports the remaining attempts. | A PIN could be refused, or a wrong result could be reported as a device error. |
| The installer is call 18, subcall 7, with `FIRMWARE` (`0x40`) in the change flags. The first two words of the secret field give a byte offset from PSRAM base and a byte length. It requires login. | [CC, PIN](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-callgate/src/pin.rs), [CC, PSRAM](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/docs/PSRAM.md) | Documented and exercised by the emulated Mk4 round trip. | The installer refuses or acts on the wrong place. A running image without a way back can strand the unit. |
| The boot program maps 8 MiB of ESP-PSRAM64H at `0x90000000` on OCTOSPI1. It keeps the last 2 KiB. The inherited memory clock is 60 MHz, with a 16-clock idle timeout. Stores need aligned whole words. The part allows CE low for up to 8 µs and requires CE high for at least 50 ns between bursts. Leave a pause before switching between stores and reads. | [CC, board](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-board/src/spec.rs), [CC, PSRAM](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/docs/PSRAM.md), [Espressif, table 10-5](https://www.espressif.com.cn/sites/default/files/documentation/esp-psram64_esp-psram64h_datasheet_en.pdf#page=20) | The part limits are specified. The emulator does not enforce them. CatCard reports corruption with mixed reads and writes. | Staged bytes can go missing or move. Readback must refuse the image. |
| The boot program brings up the rotated SSD1306 OLED. It is 128 × 64, with SPI1 SCK on PA5 and MOSI on PA7, software CS on PA4, D/C on PA8, reset on PA6. `A1` and `C8` give an upright picture. The serial clock period must be at least 100 ns. | [WL, Mk4 board](https://github.com/rsemu/wltemu/blob/81e78054c0cebae8addd95ab066aec077fd0ce22/machines/coldcard-mk4.board), [CC, OLED commands](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-ui/src/ssd1306.rs), [Solomon Systech, table 13-4](https://www.olimex.com/Products/Modules/LCD/MOD-OLED-128x64/resources/SSD1306.pdf#page=56) | Wiring and mount agree. The stock boot program draws on the emulated panel. | The image can be upside down or invisible. The trial image needs its USB road. |
| The 12 keys have open-drain rows PD8–PD11 and pulled-up columns PB0–PB2. Row order is `OK 0 X`, `9 8 7`, `6 5 4`, `3 2 1`. The matrix has no diodes in the emulator. | [WL, Mk4 board](https://github.com/rsemu/wltemu/blob/81e78054c0cebae8addd95ab066aec077fd0ce22/machines/coldcard-mk4.board), [CC, board](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-board/src/spec.rs) | The wiring is documented. Stock emulated factory tests exercise all 12 keys. | A key could be lost or mistaken for another, including OK or X. |
| There is one card slot on SDMMC1. PC8–PC11 are D0–D3, PD2 is CMD, PC12 is CK, and PC13 reads high when a card is present. | [WL, Mk4 board](https://github.com/rsemu/wltemu/blob/81e78054c0cebae8addd95ab066aec077fd0ce22/machines/coldcard-mk4.board), [CC, board](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-board/src/spec.rs), [ST, RM0432](https://www.st.com/resource/en/reference_manual/rm0432-stm32l4-series-advanced-armbased-32bit-mcus-stmicroelectronics.pdf) | The pin assignments and detect polarity agree. The stock factory journey exercises card insertion and removal. | Card reads fail, or removal can go unnoticed. USB is the other path in the trial image. |
| USB FS uses PA11 and PA12. The board has neither a battery supply nor a power button. The NFC tag is separate from the updater. | [CC, board](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/crates/catcard-board/src/spec.rs), [WL, Mk4 board](https://github.com/rsemu/wltemu/blob/81e78054c0cebae8addd95ab066aec077fd0ce22/machines/coldcard-mk4.board), [ST, RM0432](https://www.st.com/resource/en/reference_manual/rm0432-stm32l4-series-advanced-armbased-32bit-mcus-stmicroelectronics.pdf) | The wiring and power arrangement are documented. RM0432 specifies the USB supply-enable bit and HSI48. | USB could fail to enumerate. Using the Q's shutdown wiring could drive an unrelated pin. |
| The independent watchdog can reset the chip. The updater runs before it is started. The existing start code uses RTC backup register 0 to retain a mark across reset and starts SysTick for boot calls. | [ST, RM0432](https://www.st.com/resource/en/reference_manual/rm0432-stm32l4-series-advanced-armbased-32bit-mcus-stmicroelectronics.pdf), [Q report](../REPORT.md#what-the-firmware-relies-on) | Reset and timer hardware are documented. The failed-start flag survives all four emulated failure paths. The shared SysTick setup sufficed for the emulated PIN calls. | Automatic recovery could fail or a boot call could stall. Held X and power interruption are independent checks. |
| After a cut that leaves flash invalid, the boot program can ask for a card. The exact file it takes must be shown in the interrupted-install journey. | [CC, recovery paths](https://github.com/TibaneLabs/catcard/blob/b5da58fe169b08cd60405e48d4c9e3b61744bc65/docs/FLASHING.md#what-recovery-exists-per-board--read-this-before-flashing-anything), [Q report](updater-report.md) | CatCard reports a Mk4 card recovery path. The emulator confirmed recovery from six partial writes with the original file. | An interrupted install can strand the unit. |

## Official images used for the emulated Mk4

The [archive manifest](https://github.com/TibaneLabs/coldcard-firmware-archive/blob/main/signatures.txt)
and [release listing](https://coldcard.com/downloads/mk) identify the files. Both downloads were checked
against the manifest. The plain image supplies the reference payload for flash comparisons.

| File | SHA-256 |
|---|---|
| `2026-09-30T2026-v5.6.3-mk-coldcard-factory.dfu` | `5c05c0b84893fdcd384c59f3124682e915e370dc8dbd44c96b239254216f2fb2` |
| `2026-09-30T2026-v5.6.3-mk-coldcard.dfu` | `b3a284309d878c489c1233697e0096c0a328e67f2efc3390aaaf494a359c865b` |

## Emulated recovery

The factory image completed its self-test and set a test PIN using the stock menus. The trial
has a 128 × 64 OLED layout with six 21-character rows between the title and key legend. The PIN
entry masks both parts. Use 5 and 8 to move, OK to confirm and X to go back.

The signer shows the code of new words in parts of five by five squares of 12 pixels. The journeys `dice-12` and
`dice-24` read all parts from the display and put them together, and ZBar reads the digits of the same words. The
Mk4 has no scanner, so it takes words by typing only, also for *Check a backup*. `words-code` searches the memories
after a backup was typed and the signer was left alone, switched off or crashed.

| Journey | Result with stock firmware 5.6.3 |
|---|---|
| J1, microSD | Stock installed all 262,144 bytes of the trial. The trial restored the published 1,110,016-byte stock payload byte for byte. The same PIN opened the stock menu. |
| J2, USB | The computer restored the same payload without a card or key press during the update. The same PIN worked after restart. |
| J3, trial over trial | The trial installed version 3.0.1 and then 3.0.0, checking each payload in flash before restoring stock. |
| J4, broken trial | Panic, hang, stack overflow and a blank screen each led back to the updater. It reported the failed start and restored stock. |
| J5, cut power | Seven cuts left the trial intact, six left partial flash and two left the stock payload intact. The six partial writes recovered with the official file on microSD. At the 100 KiB threshold an alternate signed trial left flash unchanged. |
| J6, refusal | Both boards refused the other board's actual trial. The Mk4 also refused 64 invalid files, missing or unusable cards, a removed card and a wrong PIN. Flash was unchanged for the refusals and a good trial still installed. |

U1 to U4 cover both boards. U3 requires the signed header to allow the installing board.
The shared PSRAM code also passed the test with a memory that spoils data on overly long bursts.
The Mk4 trial has 85,656 bytes of code and constants, with a largest frame of 3,328 bytes and no
heap. The display, USB, watchdog, card and recovery results are emulator evidence. Real-unit
timing and the limits of the physical PSRAM remain open.

The [Mk4 walkthrough](first-mk4.md) covers the signer and the return to the official firmware.
The signer and the desktop simulator share the OLED face. OK advances through a review and 3
confirms the final page when signing, approving a signer list or opening a saved approval.
The passphrase review shows an open box for each space, including at the ends. A fresh press restarts the
five-minute idle timer. A held key counts once.

## Replay

From the pinned shell, run `sh signer/scripts/emulator.sh mk4` and build both boards with
`sh signer/scripts/twice.sh mk4` and `sh signer/scripts/twice.sh q`. Run `sh signer/scripts/factory.sh mk4 STATES` to take the
emulated factory unit through the stock setup with test PIN `12-3456` and save `6-pin.state`
in STATES. Run
`sh signer/scripts/journeys-mk4.sh STATES PICTURES` with the state and picture directories.
The Q build supplies the actual Q trial for the cross-board refusal. Append a journey name to run
one check. `hands-on` compares the guide pictures, `payments` and `shared` use Bitcoin Core,
`quiet` reads the OLED controller's memory after the idle lock, and `many-max` measures large payments.
