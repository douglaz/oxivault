"""spoiled.py COPY FOLDER [NAME...]: one image for each fault in what the proofs do not see, from this copy
of the sources. The journeys `spoiled-NAME` and `fault-NAME` show that the emulator and its harness catch
it."""
import os
import pathlib
import shutil
import subprocess
import sys

# Name, file, what is there, what the fault makes of it, and the image to build.
FAULTS = [
    # It has 32 seconds, so that the device comes as far as the installation.
    ("watchdog", "q/src/watchdog.rs", "pub(crate) fn mark() -> Mark {\n",
     "pub(crate) fn mark() -> Mark {\n    IWDG_KR.write(START);\n    IWDG_KR.write(UNLOCK);\n"
     "    IWDG_PR.write(6);\n    IWDG_RLR.write(4095);\n", "signer"),
    ("pause", "q/src/memory.rs", "for _ in 0..cycles {", "for _ in 0..cycles / 80 {", "signer"),
    ("bytes", "q/src/memory.rs", "unsafe { core::ptr::write_volatile((BASE as *mut u32).add(place), word) }",
     "for i in 0..4 { unsafe { core::ptr::write_volatile((BASE as *mut u8).add(4 * place + i), "
     "word.to_le_bytes()[i]) } }", "signer"),
    ("address", "q/src/boot.rs", "self.attempt[SECRET] = start;",
     "self.attempt[SECRET] = 0x9000_0000 + start;", "signer"),
    ("mark", "firmware/src/main.rs", "    q::set_mark(q::Mark::Started);\n", "", "panic"),
]
# The same for what the signer does with the hardware, for the journeys `fault-NAME`.
SIGNER = [
    # The page with the question about Update or Switch off never comes.
    ("page", "firmware/src/normal.rs", "            self.shown.show(display, frame, || scanner.listen());\n",
     "            if frame.pixel(0, 0) != oxivault_signer_screen::Color::Amber || self.food.left.get() == 0 {\n"
     "                self.shown.show(display, frame, || scanner.listen());\n            }\n", "signer"),
    ("twice", "firmware/src/keyboard.rs", "        self.held = steady | self.held & (now | self.last);\n",
     "        self.held = 0;\n", "signer"),
    ("over", "files/src/write.rs", "        if exists {\n", "        if exists && name.is_empty() {\n", "signer"),
    # The linker script refuses this by itself, so the fault takes that away as well.
    ("outer", "q/link.x", ("ORIGIN = 0x20030000,", "= ORIGIN(UPPER) + LENGTH(UPPER);"),
     ("ORIGIN = 0x90000000,", "= 0x2009e000;"), "signer"),
    ("dark", "q/src/leave.rs", "    // SAFETY: as in `reset`. What `stay_off` needs, it finds in registers.\n"
     "    unsafe { wipe(stay_off) }\n", "    stay_off()\n", "signer"),
    ("busy", "firmware/src/normal.rs", "            self.left.set(left);\n            self.watchdog.feed();\n",
     "            let _ = left;\n            self.watchdog.feed();\n", "busy"),
    # Every block is read back when it was written, and the whole file once more.
    ("unread", "files/src/write.rs",
     ("    if now == *bytes {", "if result.is_ok() && !self.reads(card, name, bytes) {"),
     ("    if now == *bytes || number > 0 {", "if result.is_ok() && name.is_empty() {"), "signer"),
    ("order", "files/src/write.rs", "        let start = self.data + first.saturating_sub(2) * self.per_cluster;\n",
     "        entries.write(card, &place)?;\n"
     "        let start = self.data + first.saturating_sub(2) * self.per_cluster;\n", "signer"),
    ("garbled", "q/src/scanner.rs", "                _ => self.bad = true,\n", "                _ => {}\n", "signer"),
    ("scanner-quiet", "firmware/src/normal.rs", "                if tick_due {\n                    return None;\n                }\n",
     "", "signer"),
    # Only the time of the last turn of the chip's counter is known after long work.
    ("slow", "firmware/src/normal.rs", "        self.cycles();\n", "", "signer"),
    ("speed", "q/src/scanner.rs", "const SPEEDS: [u32; 5] = [9600, FAST, 115_200, 38_400, 19_200];",
     "const SPEEDS: [u32; 5] = [9600, FAST, 9600, FAST, 9600];", "signer"),
    ("silent", "q/src/scanner.rs", "        while !limit.over() {\n            for speed in SPEEDS {",
     "        while !limit.over() || true {\n            for speed in SPEEDS {", "signer"),
    ("noise", "firmware/src/signer.rs", "    if let Some(noise) = machine.noise() {\n"
     "        Secp256k1.blind(&Secret(noise).0);\n    }\n",
     "    Secp256k1.blind(&Secret(machine.noise().unwrap()).0);\n", "signer"),
    # The boot program needs the generator to cut the power.
    ("power", "q/src/power.rs", "            noise::start(&time);\n",
     "            let _ = noise::start;\n            crate::reg::RNG_CR.write(0);\n", "signer"),
    ("stack", "firmware/src/signer.rs", "const STACK: usize = 24;", "const STACK: usize = 0;", "signer"),
]

MK4 = [
    ("ok", "screen/src/mk4/mod.rs",
     "                Press::Letter(b'3') if last => Key::Approve,",
     "                Press::Enter | Press::Letter(b'3') if last => Key::Approve,", "signer"),
    ("words", "screen/src/mk4/typing.rs", "            *row = word;\n",
     "            *row = if word.as_bytes() == b\"year\" { Line::of(&[b\"zebra\"]).unwrap() } else { word };\n",
     "signer"),
    ("oled", "firmware/src/mk4/display.rs",
     ("        for bank in 0..q::HEIGHT / 8 {\n",
      "        oled::draw(screen, |bank, columns| display.page(bank, columns));\n"),
     ("        if (0..q::WIDTH).all(|x| frame.pixel(x, 0) == Color::Black) { return; }\n"
      "        for bank in 0..q::HEIGHT / 8 {\n",
      "        oled::draw(screen, |bank, columns| {\n"
      "            if screen.title != b\"Locked\" || bank != 6 { display.page(bank, columns); }\n"
      "        });\n"), "signer"),
]

copy, folder = map(pathlib.Path, sys.argv[1:3])
faults = MK4 if os.environ.get("COLDCARD_BOARD") == "mk4" else FAULTS + SIGNER
for name, file, old, new, image in faults:
    if sys.argv[3:] and name not in sys.argv[3:]:
        continue
    path = copy / file
    text = path.read_text()
    spoiled = text
    for old, new in [(old, new)] if isinstance(old, str) else zip(old, new):
        assert text.count(old) == 1, f"{name} does not fit {file}"
        spoiled = spoiled.replace(old, new)
    path.write_text(spoiled)
    subprocess.run(["sh", copy / "scripts/images.sh", copy / "spoiled", image], check=True)
    path.write_text(text)
    # The copy may be on another disk.
    shutil.move(copy / "spoiled" / f"{image}.dfu", folder / f"spoiled-{name}.dfu")
    print(f"spoiled: {name}")
