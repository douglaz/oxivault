# K1b plan

The card is the first transport for the signer. Retain the proven core and
the same FAT reader and create-only writer. Bring the Mk4's word completion,
character selection and backtracking over to three buttons. Next and Previous
move the highlight and Enter accepts the highlighted action. Make deletion,
finish and cancel explicit choices in character and word entry. On review pages,
use Next and Previous to move through the text, and require a separate Enter
on a final approval page. Use the same navigation for passphrase characters
and keep typed values out of unrelated pages.

The trial payload is about 26 KiB. Its largest measured compile-time frame
is 1,376 bytes and the link leaves at least 64 KiB for stack. The SoC has
6 MiB of general SRAM plus 2 MiB for the accelerator. Keep words, passphrase,
seed and key material on the general-SRAM stack and reserve at least the
existing Mk4 file budget of 160 KiB. Keep hart 1 asleep and leave the camera
and its DMA output off while handling secrets. The panel retains its GRAM
until overwritten, so clear a secret page before displaying a different one.
Use the reset-time wipe and check that secrets disappear after cancellation,
idle expiry, an explicit forget and both reset paths.

The signer has no measured K210 image size or signature time in this run.
Measure both from the first linked K1b image, separating key setup from
single-input ECDSA and Schnorr signing. Measure the stack under the 64-input
case and verify the chosen watchdog window against the longest interval
between feeds. Add QR input after the card journey passes if the camera
preview and capture can be verified in both orientations.
