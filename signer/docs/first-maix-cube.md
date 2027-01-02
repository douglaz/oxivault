# The first try on a Sipeed Maix Cube

**Take a spare Cube that never held a wallet.** Nobody has tried this on a real Cube yet, the way back included. The
order was rehearsed in the emulator with exactly these files (`signing.py`, journey `hands-on`, and `back.py`), and the
pictures are from there. The emulator has no programmer: what this page says about it is from the documents of others.
You may lose the board.

**Never type real words on this device.** There is no procedure for real words. The Cube cannot protect them:

- It has **no PIN and no secure element**. Whoever holds the Cube holds all that it has.
- **Whoever holds the cable can replace the program.** The chip's own loader can also [read and write
  memory](https://github.com/kendryte/kflash.py) over the same cable. The program never ends that, because it would mean
  writing to memory that can be written once. So **words may be read by whoever takes the Cube while they are in its
  memory**: a restart into the loader does not wipe them. Forget them, or switch off, before you put it down. The
  program then writes zeros over them, also past the chip's cache, which may keep a write for itself. Nobody has read the
  memory of a real chip to [see that they are gone](maix-cube.md#the-signer).
- Its chip has no generator of random numbers that its maker documents. New words come from your dice alone.

**A second file is a second payment** even if the computer says the first failed and asks you to sign again, because
both can go through and the signer keeps no record of what it signed.

**Get ready.** `sh signer/scripts/cube-image.sh FOLDER` makes `trial.bin` and `signer.bin`. Put
[payment.psbt](first-device/payment.psbt) on a microSD card with FAT32 format that has nothing you need. Look at the board
for the revision 2757, to which our [notes](maix-cube.md) belong. Find the switch on its edge with its three directions,
Previous, Enter and Next, and the separate power button.

1. **Keep what is on it.** Connect the USB-C plug. With [ktool](https://github.com/loboris/ktool), *Read* the whole
   flash, 16 MiB from offset 0. Read it a second time and compare the two files byte for byte. Keep one copy elsewhere.
2. **Install `trial.bin`** with ktool or [kflash](https://github.com/kendryte/kflash.py) at offset 0, with the option
   that adds the header of the K210 (length and checksum). Never use encryption, protection or anything that has to do
   with OTP, which cannot be undone. Stop if reading back gives something else.
3. **Try the parts.** The first page says *MAIX CUBE TRIAL*. Next goes on through colors, the three buttons, the card,
   the power chip, the watchdog and a crash. The card page writes `trial.txt` after a second Enter. The two last tests
   start the Cube again, and its first page must then name the reason.
4. **Go back, the most important test.** Write your copy of the whole flash at offset 0 as **raw data, without the
   header**. Read it back and compare. The Cube must be as it was before. Then install `signer.bin`, as in step 2.
5. **Pull the cable before you type any words.** The Cube has a battery. If it has gone off, a short press of the power
   button starts it. Do not hold Next meanwhile: its pin calls the chip's loader, and the display stays dark. [The first
   page](first-maix-cube/first.png) says that it is for test coins.
6. **Type the words.** The last line always says what Enter does, and the marked place is what it takes. Previous and
   Next move the mark. If you hold them, they go on. Choose *Type the words*: `legal winner thank year wave sausage
   worth useful legal winner thank yellow`. [Only letters that lead to a word](first-maix-cube/letters.png) are there,
   and the last few words come as a list, so a word takes about 15 presses. The passphrase is `TREZOR`, from *Capital
   letters*. After about 250 presses the page must say [Wallet 1ddb040f](first-maix-cube/wallet.png).
7. **Receive.** *Show the account*, *SegWit (tb1q)*, *Go on*, *Save to the card* gives the file for Sparrow (*Output
   Descriptor*). For every address that Sparrow shows, choose *Show an address* with the same kind, account and number,
   and [compare each group of four](first-maix-cube/address.png). Enter leads to the QR code and to other numbers.
8. **Sign.** *Sign a file*, `payment.psbt`. Read each page, and go on with Enter. On [the last
   one](first-maix-cube/sign.png) the mark is on the way back. Go up to *Sign the payment* and press Enter. [One more
   question](first-maix-cube/sign-now.png) has its mark on *Not yet*: go down to *Sign now*. Whoever only repeats one or
   two of the buttons does not sign. *Save to the card*. On the computer, `cmp` must find `payment-signed.psbt` equal to
   [this one](first-device/payment-signed.psbt).
9. **The same with QR codes**, without the card. In Sparrow, open `payment.psbt` and choose *Show PSBT as QR...* and
   BBQr, or show the file with another program that knows BBQr. On the Cube choose *Sign from QR codes* and hold the
   camera before the code, about as far away that the whole code fits into [the small picture](first-maix-cube/scan.png).
   **That picture must be upright and not mirrored**, which only a real Cube can show. The last line counts the parts
   that were read. The review is the one of step 8. After *Sign now* choose *Show as QR codes* and let Sparrow's camera
   look at the [two codes](first-maix-cube/codes.png) that take turns. If *The camera does not answer*, write that down
   and go on with the card.
10. **Switch off** from the menu. Everything is forgotten, and the Cube turns its power off. If [this
    page](first-maix-cube/off.png) stays, the words are overwritten but the power is on: hold the power button for [8
    seconds](https://wiki.sipeed.com/soft/maixpy/en/develop_kit_board/maix_cube.html).
11. **Go back again.** Write your copy of the whole flash as in the first half of step 4, read it back and compare. Leave
    `signer.bin` out this time.

*Forget the words* and five minutes without a press overwrite the words too.

**Stop and write down what you see** if a page differs from its picture, if the display stays dark, if *Started again*
comes without a reason, or if you wait more than 10 seconds for a page or a whole minute for a code. Going back as in
step 4 should then still work, because our images cannot write to the flash. It needs a cable, the chip's loader, and the copy from step 1. If the USB chip or the
reset line fails, nothing here helps.

## New words from dice

*New words from dice* asks for at least 50 throws of a fair die for 12 words, or 99 for 24. Mark the number you have
thrown and press Enter. Next goes from 6 around to *Delete* and *Make*, and then back to 1. Keep other people away from
the display, write the numbered words on paper, and type them back in order. Use these words for a test only.

After you have typed them back, *Draw it on paper* shows the same words as a QR code, five by five squares at a time.
*Scan the drawing* then tells whether you drew it right. **Whoever finds or photographs this drawing has the words**, and the passphrase is not in
it. [What the code is](../README.md#seed-words-as-a-code-on-paper)
