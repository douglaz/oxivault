# First try on a Coldcard Mk4

Use a disposable test wallet and test coins. Practice the return to the official firmware in the
emulator before trying the signer on a physical Mk4. The Mk4 runs on USB power. Leave power and the
microSD card in place during installation.

## Prepare the files

1. In the pinned shell, run `sh signer/scripts/twice.sh mk4`. It compares two independent builds
   of `trial.dfu` and `signer.dfu` in `signer/.work/images-mk4/`.
2. Copy `trial.dfu`, then `signer.dfu` when needed, to a FAT32 microSD card. Keep a second card
   with the [official Mk4 firmware](coldcard-mk4.md#official-images-used-for-the-emulated-mk4) for recovery.
3. Use the [test payment](first-device/payment.psbt) and
   [expected signed file](first-device/payment-signed.psbt) from the Q walkthrough. Put
   `payment.psbt` in the card's main folder.

## Try the way back, then sign

1. In the official firmware, use *Advanced/Tools*, *Upgrade Firmware*, and *From MicroSD* to
   install `trial.dfu`. Read the developer-key warning. The trial menu should appear after reboot.
2. Choose *Test display and keys*. Check the display and press all 12 keys. Press X twice to leave
   the key test. Check the microSD slot with *Test the card*.
3. Choose *Update*, or hold X at startup until the updater appears. Insert the official firmware
   card. Check the filename, signer and version. Enter the two parts of the test PIN and read the
   last question before choosing **OK**. After restart, confirm the official firmware accepts the
   same PIN.
4. Repeat the trial installation. Use the trial's updater to install `signer.dfu`. The first
   screen should say *For test coins only*.
5. Choose *Type the words*. The test words are
   `legal winner thank year wave sausage worth useful legal winner thank yellow`. Type the
   letters of each word with the phone digits shown on the OLED. Press **OK** to select the list,
   use **5/8** to highlight the full word, and press **OK** to take it. X removes a digit or the
   last word. After the twelfth word, press **0**.
6. Enter the test passphrase `TREZOR`. **5/8** moves one character and **7/9** moves four.
   **2** jumps to uppercase, **4** to lowercase, and **6** to digits. **OK** adds the highlighted
   character and X removes the last one. **0** shows the whole entry with its character count.
   Read it and press **OK**. The wallet title should be *Wallet 1ddb040f*.
7. Choose *Sign a file* and select `payment.psbt`. Read every page. **OK** advances through the
   review. At *Sign this transaction?*, press **3**. Choose *Save to the card*. On the computer,
   compare the saved file byte for byte with `payment-signed.psbt`.
8. Choose *Update* and restore the official firmware again. Verify that it accepts the same PIN.

To receive, choose *Show an address* and select the address type and account. Compare the whole
address with the one on your test wallet before sharing it. **7/9** moves between addresses,
**0** enters an index, and **OK** shows the QR code.

*Forget the words* wipes the wallet. The signer also locks after five minutes without a key.
*Switch off* wipes the wallet and blanks the screen. Unplug USB to cut power.

If the display goes dark during installation, leave power connected and wait. If power was lost
during installation, leave the card with the same firmware file inserted when restarting. If
the signer stops while doing something else, restart it holding X and return by the updater.
