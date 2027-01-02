# The first try on a device

**Nobody has tried this on a real device yet, and it can cost you the device.** Take a Coldcard Q that you can afford to
lose, **without any money on it**, and without the only copy of anything. This order was rehearsed in the emulator with
exactly these files (`journeys.sh hands-on`), and the pictures are from there.
The [Mk4 report](coldcard-mk4.md) covers the separate trial and its emulated recovery.

**The PIN, before anything else.** The way back needs it, and after 13 wrong PINs the device is destroyed for ever. The
device must have the official firmware 1.5.3Q and a PIN that **you have already logged in with on this very device**, and have
written down. **If you are not sure of the PIN, or somebody may have mistyped it before, do not try one: take another
device.** Later, if a PIN is refused or a page says *Few attempts left*, press Cancel and stop.
The trial image stops PIN attempts over the cable when seven remain, leaving those attempts to the device's own pages.

**A second file is a second payment** even if the computer says the first failed and asks you
to sign again, because both can go through and the signer keeps no record of what it signed.

**Get ready.** `sh signer/scripts/twice.sh` leaves `trial.dfu` and `signer.dfu` in `signer/.work/images`. Put them on
card **A**, with [payment.psbt](first-device/payment.psbt). Use a FAT32 card. It may have at most 256 GB: a larger one
can be read, but the signer cannot write to it. Card **B** has only the official file,
`2026-09-30T2025-v1.5.3Q-q1-coldcard.dfu`. Use fresh batteries, and always the **upper slot**.

**Never interrupt an installation.** It begins when you confirm it, and ends when the device has started again and shows a
menu or asks for the PIN. In between, never switch off, never hold the power button, and leave the batteries and the
card in, **also if the display is dark or nothing moves**. The boot program can still be writing flash. In the emulator, a
power cut even 1.7 seconds into installation left the device asking for the card. Only the boot program can save
the device then, using the same file on the card. Nobody has seen that work on a real device.

At every start of our firmware a red warning stays for about 20 seconds: wait.

1. **Install the trial image.** Card A. *Advanced/Tools*, *Upgrade Firmware*, *From MicroSD*, `trial.dfu`, and Enter
   at the end of the text. Its [menu](first-device/trial.png) comes.
2. **Try the parts.** *Test display and keys*: four [colors](first-device/colors.png) and a whole white line around
   them, then a [mark for each key](first-device/keys.png). Cancel twice. *Test the card*:
   [it works and writes a file](first-device/card.png). *Test the scanner*: any QR code
   [shows its text](first-device/scanner.png). *Test a reset*, *By the watchdog*: after 4 seconds it starts again, and
   [the updater comes](first-device/stopped.png).
3. **Go back, the most important test.** Card B, Enter, and Enter on the file. The page names the
   *Official firmware*. Type your PIN, and Enter at [the last question](first-device/install.png). The official firmware
   starts and takes the same PIN.
4. **Install the signer.** Like step 1, with `signer.dfu`. [Its first page](first-device/signer.png) comes.
5. **Receive and sign.** *Type the words*: `legal winner thank year wave sausage worth useful legal winner thank yellow`, with the
   passphrase `TREZOR`. The page must say [Wallet 1ddb040f](first-device/wallet.png).

   Before receiving test coins, export the account to Sparrow and open its *Receive* tab. Choose
   *Show an address* on the Q, then the kind and account used by Sparrow. Pick Sparrow's address number
   with the arrows or type it after pressing `i`. Compare every group of four with the address in Sparrow.
   Press `q` for the code with the full text beside it. Use the number Sparrow shows. By default it
   looks only 20 addresses beyond the last one it saw used. Cancel goes back to the wallet menu.

   Card A, *Sign a file*,
   `payment.psbt`: [read the pages](first-device/payment.png), then [Y](first-device/sign.png), and
   [save it](first-device/saved.png). On the computer, `cmp` must find it equal to
   [payment-signed.psbt](first-device/payment-signed.psbt).
6. **Go back again.** Go back to the wallet, put card B in, choose *Update*, and go on as in step 3.

**If it stands still or goes dark, and no installation is going on:** hold the power button for 5 seconds. Then switch on and
hold **Cancel** until the updater's page comes, which takes half a minute, and go on with step 3.

**If it does so during an installation,** wait. Half an hour costs nothing. If the power was cut after all, leave the card with
the file that was being installed in the upper slot, or give it that one when it asks for a card.

**Stop and write down what you see** if a page differs from its picture, if the time between a key and the next
page is above 5 seconds, or if the official firmware refuses a file.


## Try dice with a disposable test wallet

Choose *New words from dice*. Throw a fair six-sided die at least 50 times for 12 words or 99
times for 24 words. You can throw one die repeatedly. If you use several, read their results in
a fixed order. Use the keys 1 to 6 and press Delete to take back the last throw.
Keep the screen away from other people and cameras. Write the numbered words on paper and type
them back in order before entering a passphrase.

After you have typed them back, *Draw it on paper* shows the same words as a QR code, five by five squares at a time.
*Scan the drawing* then tells whether you drew it right. **Whoever finds or photographs this drawing has the words**, and the passphrase is not in
it. [What the code is](../README.md#seed-words-as-a-code-on-paper)

For a comparison, run an [independent calculation](../README.md#new-words-from-dice) offline with the
same throwaway throws. Start over with fresh throws for any wallet you intend to use. Never enter
its throws into a computer. The payment in this guide uses the published test words in the step
above. Choose *Forget the words* and enter those words before trying that payment.
