# First Maix Cube trial

This procedure has only been exercised in Renode. Leave the real Cube in
its box until its owner approves an installation. This trial has no signer.
Keep any device that has held real keys out of this procedure.

1. Check the label and board revision against the 2757 schematic. Identify
   the three sides of the user switch, the separate power button and the
   microSD slot. Use a stable USB-C data connection. The CH552T bridge
   presents a serial device and controls K210 reset and ISP entry.
   [Sipeed Cube guide](https://wiki.sipeed.com/soft/maixpy/en/develop_kit_board/maix_cube.html)
2. Before writing anything, use Ktool's **Read** operation in the Cube's
   serial ISP mode to save the entire 16 MiB flash, starting at offset zero.
   Read it a second time, compare the two files byte for byte and retain a
   checksum with the backup. Keep one copy elsewhere. Ktool can also verify
   contents after a write.
   [Ktool read, write and verify operations](https://github.com/loboris/ktool)
3. Following owner approval, choose the Cube layout in the programming tool
   and write the plain `trial.bin` payload at offset zero with the K210
   firmware header enabled. The programming tool adds the flag, length and
   checksum. Leave encryption, protection, OTP programming and chip-wide
   erase off. Stop on a failed read-back or a board that does not re-enter ISP.
   [Kflash format and board options](https://github.com/kendryte/kflash.py)
4. The first page says *MAIX CUBE TRIAL*. Next advances through colors, a
   three-button check, microSD, the power chip, watchdog and crash. The card
   check lists files. Enter displays a confirmation, then Enter again adds
   `trial.txt`. Use a disposable card. Each reset test also asks for a
   second Enter. Expect the corresponding reason on the first page. The
   camera is deferred. The signer will use the card first.
5. To restore the factory program, re-enter ISP and write the complete saved
   flash from offset zero as **raw data**, with firmware header disabled.
   Read back and compare it before restarting. A wrong offset or accidental
   extra header can leave the program unbootable. If the serial bridge, reset
   or ISP pin stops working, this procedure has no recovery route. Erase and
   OTP changes can leave no usable backup or way back.

The Cube has neither a secure element nor a PIN in this trial. A computer
connected to the programming cable can replace the program. The trial
keeps nothing on the Cube itself.
