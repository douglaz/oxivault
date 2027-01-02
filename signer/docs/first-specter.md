# The first try on a Specter DIY board

**Take a spare board that never held a wallet.** Opening a locked board, in step 1, erases everything inside the chip, and
nothing brings it back. Installing writes over it too.

**If the board ever held a wallet, stop here.** Go on only if you have got every one of these wallets back **on another
device**, from your written copy alone: the words, the passphrase if there was one, and for multisig the wallet's
description with all its keys. Compare an address of each. Words on paper that nobody has tried are not enough.

**Nobody has tried this on a real board yet**, the way back included. This order was rehearsed in the emulator with exactly
these files (`signer.py`, journey `hands-on`), and the pictures are from there. The emulator has no programmer and no lock
of the memory: what this page says about them is from the documents of ST and Specter. You may lose the board.

**Never type real words on this board.** There is no procedure for real words yet.
With the memory lock open, a computer connected to the ST-LINK plug can replace the program
and may read memory. The signer is then no longer separate from that computer.
The published test words put no real money at risk.

**A second file is a second payment** even if the computer says the first failed and asks you
to sign again, because both can go through and the signer keeps no record of what it signed.

**Get ready.** `sh signer/scripts/disco-image.sh FOLDER` makes `trial.bin` and `signer.bin`. For the way back, take
`initial_firmware_v1.10.5.bin` from [Specter's release](https://github.com/cryptoadvance/specter-diy/releases/tag/v1.10.5);
keep it at hand, and check it **before you erase anything**. `sha256sum` must say exactly

```
b46b6b3ea256bc9f9d4da4250c0d6ffdfc1800cbb44a8845810e045c5e8cae01  initial_firmware_v1.10.5.bin
```

Put [payment.psbt](first-device/payment.psbt) on a FAT32 card that has nothing you need, and put the card into the
board. It may have at most 256 GB: a larger one can be read, but the signer cannot write to it. The scanner is optional.
For installation, with power off, put JP2 on STLK (pins 3 and 4) and keep JP5 closed. Connect the computer by a data
cable to the ST-LINK mini-USB plug (CN1).
The computer then shows a drive, `DIS_F469NI`. To **install** an image, copy it there and wait until
the board starts again.

1. **Erase, if Specter is on the board.** It locks the memory against reading. In STM32CubeProgrammer, connect
   over ST-LINK and look at the option byte RDP, without changing it.
   - **Never set it to `CC`.** That lock is for ever, and nobody can undo it. If it is `CC` already, nothing can be
     installed: stop.
   - `AA` is open: go on with step 2.
   - At `BB`, set it to `AA`, and change nothing else. **This erases everything inside the chip.**
2. **Install `trial.bin`.** [Its first page](first-specter/trial.png) says which glass and which touch chip it found.
   Hold the board so that you can read it.
3. **Try the parts**, with the button on the right.
   - Four [colors](first-specter/colors.png) and a whole white line around them.
   - [Your finger](first-specter/touch.png): a mark follows it, and each corner that you touch turns green.
   - [The files of the card](first-specter/card.png), then *Write file* and *Yes*. The next page says that
     [`trial.txt` was saved](first-specter/written.png). Touch *Scan* there, and hold a short QR code before the scanner:
     [its text comes](first-specter/scanner.png).
   - [The generator](first-specter/random.png), then the reset by the watchdog: after 4 seconds
     [the first page](first-specter/watchdog.png) says so. Go through the pages again, but skip this reset, for the reset
     after [a crash](first-specter/crash.png).
4. **Go back, the most important test.** Install `initial_firmware_v1.10.5.bin`. Specter starts, and asks for a new PIN.
   It may have locked the memory again. Then do step 1 once more.
5. **Install `signer.bin`.** [Its first page](first-specter/signer.png) comes, upright.
   **Before typing any words, disconnect the computer.** Unplug CN1. With the board unpowered,
   move JP2 to USB (pins 5 and 6) and leave JP5 closed. Power the board from a standalone 5 V USB
   wall charger through the user USB FS plug (CN13). Leave CN1 empty. See
   [ST UM1932, Rev 5, section 4.2.1 and Table 3](https://www.st.com/resource/en/user_manual/um1932-discovery-kit-with-stm32f469ni-mcu-stmicroelectronics.pdf#page=12).
6. **Receive and sign.** *Type the words*: `legal winner thank year wave sausage worth useful legal winner thank yellow`, with the
   passphrase `TREZOR`. The page must say [Wallet 1ddb040f](first-specter/wallet.png).

   Before receiving test coins, export the account to Sparrow and open its *Receive* tab. On the
   board touch *Show an address* and pick the same kind and account. Touch *Index* to enter the number
   in Sparrow and compare every group of four. *QR code* shows the code with the full text below it.
   Use Sparrow's number. By default it looks only 20 addresses beyond the last one it saw used.
   Touch *Wallet* to return to the menu.

   *Sign a file*, `payment.psbt`:
   [read the pages](first-specter/payment.png), touch [Sign](first-specter/sign.png) on the last one, and
   [save it](first-specter/saved.png). On the computer, `cmp` must find `payment-signed.psbt` equal to
   [this one](first-device/payment-signed.psbt).
7. **Switch off.** Everything is forgotten, and [this page](first-specter/off.png) stays until you pull the cable.
8. **Go back again.** Unplug the charger. With power off, return JP2 to STLK, then reconnect
   the computer to CN1 for installation as in step 4.

**Stop and write down what you see** if a page differs from its picture, if the glass stays dark, if the first
page comes again and again, if the drive has a file `FAIL.TXT`, or if you wait more than 10 seconds for a page.
Step 4 should then still work, because our images cannot change the memory of the programs. It needs the
programmer on the board, an open lock, and the file that you have checked. On a real board nobody has shown it yet.


## Try dice with a disposable test wallet

Choose *New words from dice*. Throw a fair six-sided die at least 50 times for 12 words or 99
times for 24 words. You can throw one die repeatedly. If you use several, read their results in
a fixed order. Touch the six number buttons and use Delete to take back the last throw.
Keep the screen away from other people and cameras. Write the numbered words on paper and type
them back in order before entering a passphrase.

After you have typed them back, *Draw it on paper* shows the same words as a QR code, five by five squares at a time.
*Scan the drawing* then tells whether you drew it right. **Whoever finds or photographs this drawing has the words**, and the passphrase is not in
it. [What the code is](../README.md#seed-words-as-a-code-on-paper)

For a comparison, run an [independent calculation](../README.md#new-words-from-dice) offline with the
same throwaway throws. Start over with fresh throws for any wallet you intend to use. Never enter
its throws into a computer. The payment in this guide uses the published test words in the step
above. Choose *Forget the words* and enter those words before trying that payment.
