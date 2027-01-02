# First try on a Coldcard Mk4

**Nobody has tried this on a real device yet, and it can cost you the device.** This guide is for someone
with a Coldcard Mk4 that has never held money. Use one you can afford to lose. Keep a copy elsewhere
of anything on the device. The steps and pictures come from an emulated Mk4 using the same files.

**Check the PIN first.** Use official firmware 5.6.3 and a PIN you have already used to log in on this
very unit and have written down. If you are unsure of the PIN or someone may have mistyped it,
use another unit. If it refuses a PIN or says *Few attempts left*, press X and stop.

**A second signed file is a second payment.** Both can go through even if the computer says the first
one failed. The signer keeps no record of what it signed.

**Get two FAT32 microSD cards of at most 256 GB.** In the pinned shell, run `sh signer/scripts/twice.sh mk4`.
Put `trial.dfu` and `signer.dfu` from `signer/.work/images-mk4/` and [payment.psbt](first-device/payment.psbt)
on card A. Put only the [official Mk4 file](coldcard-mk4.md#official-images-used-for-the-emulated-mk4)
`2026-09-30T2026-v5.6.3-mk-coldcard.dfu` on card B.

**Never unplug USB or remove the card during installation.** From the moment you confirm, leave both in
until you see a menu or a PIN prompt. Wait even if the display goes dark. If power was cut, leave the
card with the same file inserted when you reconnect USB. Use that card if the boot program asks for one.
The warning at startup can take about 20 seconds.

1. Insert card A. In the official firmware choose *Advanced/Tools*, *Upgrade Firmware*, *From MicroSD*,
   and `trial.dfu`. Read the warning to the end, then press OK. [Trial menu](first-mk4/trial.png)
2. Choose *Test display and keys*. Check the two halves of the screen, press OK, then press all 12 keys,
   with X last. Press X again to leave. Choose *Test the card* and confirm the write. Choose *Test a reset*, then
   *By the watchdog*. [Display](first-mk4/display.png) · [Keys](first-mk4/all-keys.png) ·
   [Card](first-mk4/written.png) · [Updater after reset](first-mk4/stopped.png)
3. **Go back.** Insert card B, press OK, and check the file. It must say *Official firmware*. Enter the two
   parts of your PIN and read the last question before pressing OK. The official firmware should start
   and accept the same PIN. [Last question](first-mk4/install.png)
4. Repeat step 1 with `signer.dfu`. You can try dice here before typing the test wallet. [Signer](first-mk4/signer.png)
5. Choose *Type the words*. Use the phone digits for `legal winner thank year wave sausage worth useful legal winner thank yellow`.
   Press OK for each list, use 5 and 8 to find the full word, and press OK to take it. X erases a digit or
   the last word. Press 0 after the twelfth word. For `TREZOR`, 2 jumps to uppercase, 5 and 8 move one
   character, and 7 and 9 move four. OK adds a letter and X erases. Press 0 to read the whole passphrase,
   then OK. [Wallet 1ddb040f](first-mk4/wallet.png)

   Save the SegWit account 0 with *Show the account* and import it in Sparrow on testnet.
   Open Sparrow's *Receive* tab. On the Mk4 choose *Show an address*, SegWit and account 0. Use 7 and 9
   to move, or 0 to enter Sparrow's address number. Compare every group of four before using the address.
   OK shows the code and X goes back. [Address](first-mk4/address.png) · [QR code](first-mk4/address-qr.png)

   With card A, choose *Sign a file* and `payment.psbt`. Read every page. OK goes on and **3** signs at
   the last question. Save to the card. On the computer use `cmp` to compare the saved file with
   [payment-signed.psbt](first-device/payment-signed.psbt). [Review](first-mk4/payment.png) ·
   [Sign](first-mk4/sign.png) · [Saved](first-mk4/saved.png)
6. Choose *Done*, put card B in, choose *Update*, and restore the official firmware as in step 3.

**If the device stalls outside an installation**, unplug USB, reconnect it while holding X, and wait for
the updater. Go on with step 3. **Stop and write down what you see** if a page differs from its picture,
if an ordinary key takes more than five seconds to bring up the next page, or if the official firmware
refuses a file. Startup, PIN checks and installation take longer.

**Try dice with a disposable wallet.** Choose *New words from dice*. Throw a fair six-sided die at least
50 times for 12 words or 99 times for 24. Use keys 1 to 6 and X to undo a throw. To throw the rolls away,
press 0, then choose *Discard*. Hide the display from other people and cameras. Write the numbered words on paper
and enter them again in order. Compare only throwaway rolls with the [independent check](../README.md#new-words-from-dice).
Keep real wallet rolls off the computer. Choose *Forget the words* before trying the payment above.

After you have typed them back, *Draw it on paper* shows the same words as a QR code, five by five squares at a time.
The Mk4 has no scanner, so only another signer can tell whether the drawing is right. **Whoever finds or photographs this drawing has the words**, and the passphrase is not in
it. [What the code is](../README.md#seed-words-as-a-code-on-paper)
