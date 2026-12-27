# The first try on a Specter DIY board

**Take a spare board that never held a wallet.** Opening a locked board, in step 1, erases everything inside the chip, and
nothing brings it back. Installing writes over it too.

**If the board ever held a wallet, stop here.** Go on only if you have got every one of these wallets back **on another
device**, from your written copy alone: the words, the passphrase if there was one, and for multisig the wallet's
description with all its keys. Compare an address of each. Words on paper that nobody has tried are not enough.

**Nobody has tried this on a real board yet**, the way back included. This order was rehearsed in the emulator with exactly
these files (`signer.py`, journey `hands-on`), and the pictures are from there. The emulator has no programmer and no lock
of the memory: what this page says about them is from the documents of ST and Specter. You may lose the board.

**Get ready.** `sh signer/scripts/disco-image.sh FOLDER` makes `trial.bin` and `signer.bin`. For the way back, take
`initial_firmware_v1.10.5.bin` from [Specter's release](https://github.com/cryptoadvance/specter-diy/releases/tag/v1.10.5);
keep it at hand, and check it **before you erase anything**. `sha256sum` must say exactly

```
b46b6b3ea256bc9f9d4da4250c0d6ffdfc1800cbb44a8845810e045c5e8cae01  initial_firmware_v1.10.5.bin
```

Put [payment.psbt](first-device/payment.psbt) on a card with FAT format that has nothing you need, and put the card into
the board. The scanner is optional. The jumper for the power is on STLK, and a data cable goes into the mini-USB
connector marked ST-LINK. The computer then shows a drive, `DIS_F469NI`. To **install** an image is to copy it there and
to wait until the board starts again.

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
6. **Sign.** *Type the words*: `legal winner thank year wave sausage worth useful legal winner thank yellow`, with the
   passphrase `TREZOR`. The page must say [Wallet 1ddb040f](first-specter/wallet.png). *Sign a file*, `payment.psbt`:
   [read the pages](first-specter/payment.png), touch [Sign](first-specter/sign.png) on the last one, and
   [save it](first-specter/saved.png). On the computer, `cmp` must find `payment-signed.psbt` equal to
   [this one](first-device/payment-signed.psbt).
7. **Switch off.** Everything is forgotten, and [this page](first-specter/off.png) stays until you pull the cable.
8. **Go back again**, as in step 4.

**Stop and write down what you see** if a page differs from its picture, if the glass stays dark, if the first
page comes again and again, if the drive has a file `FAIL.TXT`, or if you wait more than 10 seconds for a page.
Step 4 should then still work, because our images cannot change the memory of the programs. It needs the
programmer on the board, an open lock, and the file that you have checked. On a real board nobody has shown it yet.
