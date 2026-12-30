#!/usr/bin/env python3
"""signer_faults.py FOLDER PANEL TOOLS [NAME...]: the journeys on trial. Each fault goes into a copy of the
sources, and the journey named with it must fail with these words."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import subprocess
import sys

SIGNER = Path(__file__).resolve().parents[2]
PARTS = ("card", "core", "curve", "disco", "files", "q", "screen", "scripts", "specter", "touch")
# Name, journey, what it says, and the file, what is there and what the fault makes of it, once or more.
FAULTS = [
    ("next-approves", "fingers", "Next once more on the last page", "touch/src/face.rs",
     "            let area = Area::new(EDGE, 500, 300, HIGH + 16);\n", "            let area = place(2);\n"),
    ("letter-twice", "fingers", "A light finger", "touch/src/finger.rs",
     "const LIFTED: u8 = 2;", "const LIFTED: u8 = 1;"),
    ("old-page-stays", "card", "", "touch/src/face.rs",
     "        self.wipe();\n        self.finger", "        self.finger"),
    ("row-cut-off", "card", "Page 1:", "touch/src/face.rs",
     "        self.rows(rows);\n        let (at, all)",
     "        self.rows(&rows.map(|row| &row[..row.len().min(18)]));\n        let (at, all)"),
    ("words-stay-in-picture", "secrets", "at the passphrase", "touch/src/passphrase.rs",
     "        self.page(\n            if approval_name {", "        self.title(\n            if approval_name {",
     "touch/src/passphrase.rs", "Area::new(0, SHOWN - 4, WIDTH, KEYS - SHOWN)",
     "Area::new(0, SHOWN + 96, WIDTH, KEYS - SHOWN - 100)"),
    ("start-keeps-picture", "mistakes", "The start leaves the sdram", "disco/src/display.rs",
     "        write(address, 0);\n", "        let _ = address;\n"),
    ("secret-left-behind", "secrets", "after Forget the words: ", "screen/src/app.rs",
     "        app.wipe_wallet();\n        wipe_stack(stack);\n", "        app.wipe_wallet();\n", "screen/src/app.rs",
     "        match &wallet {\n            Some(master) => self.home(&master.0, wallet_file),\n            None => Ok(Next::Start),\n        }\n",
     "        let end = match &wallet {\n            Some(master) => self.home(&master.0, wallet_file),\n            None => Ok(Next::Start),\n"
     "        };\n        core::mem::forget(wallet);\n        end\n"),
    ("hang-is-fed", "mistakes", "'Started again' did not come", "disco/src/lib.rs",
     "    MILLIS.fetch_add(1, Ordering::Relaxed);", "    MILLIS.fetch_add(1, Ordering::Relaxed);\n    feed_watchdog();"),
    ("finger-goes-through-pages", "fingers", "A finger from the page before", "touch/src/face.rs",
     "        self.wipe();\n        self.finger = Finger::new();", "        self.wipe();"),
    ("two-fingers-are-one", "fingers", "two fingers:", "disco/src/touch.rs",
     "            2 => return Ok(Fingers::More),", "            2 => {}"),
    ("counts-when-put-down", "fingers", "", "touch/src/face.rs",
     "                    if let Some(button) = chosen {",
     "                    if let Some(button) = after.filter(|_| before.is_none()).or(chosen) {"),
    ("off-starts-again", "secrets", "'Switched off' did not come", "disco/src/lib.rs",
     "    write(RESET_NOTE, OFF);\n", ""),
    ("spoiled-scan-taken", "scanners", "'That was not readable'", "disco/src/scanner.rs",
     "                _ => return Err(ScanError::BadText),", "                _ => {}"),
    ("half-hour", "quiet-words", "'Locked' did not come", "touch/src/face.rs",
     "                    if self.ticks >= LONGEST {", "                    if self.ticks >= 6 * LONGEST {"),
    ("hold-goes-on", "codes", "The code did not stay", "touch/src/codes.rs",
     "                        moves = !moves;", "                        moves = true;"),
    ("card-error-hidden", "pulled", "point 1:", "specter/src/device.rs",
     "        oxivault_signer_card::save(&mut card, &volume, name, bytes)",
     "        let _ = oxivault_signer_card::save(&mut card, &volume, name, bytes);\n        Ok(())"),
    # The check of the image refuses this too, so the fault takes that away as well.
    ("file-outside", "secrets", "something else is in the outer memory",
     "disco/link.x", "*(.bss.*5OUTER*)", "*(.bss.*5OUTER* .bss.*5INNER*)",
     "scripts/disco-image.py", "memory = OUTSIDE if outside else INSIDE", "memory = range(1 << 32)",
     "scripts/disco-image.py", "assert (sizes[0]", "assert True or (sizes[0]"),
]


def build(folder, copy, fault):
    """The image with this fault. All of them share what does not change."""
    name, _, _, *edits = fault
    changed = {}
    for file, old, new in zip(edits[::3], edits[1::3], edits[2::3]):
        path = copy / file
        text = path.read_text()
        changed.setdefault(path, text)
        if text.count(old) != 1:
            sys.exit(f"{name} does not fit {file}")
        path.write_text(text.replace(old, new))
    os.utime(copy / "specter/src/main.rs")
    done = subprocess.run(["sh", copy / "scripts/disco-image.sh", folder / name, "signer"], capture_output=True,
                          text=True, env=dict(os.environ, DISCO_TARGET=str(folder / "target")))
    if done.returncode:
        sys.exit(f"{name}: {done.stdout[-500:]}{done.stderr[-2000:]}")
    for path, text in changed.items():
        path.write_text(text)
    # Cargo does not know that the program depends on this.
    os.utime(copy / "specter/src/main.rs")
    return folder / name / "signer.bin"


def check(folder, panel, tools, fault, image):
    name, journey, says, *_ = fault
    done = subprocess.run([sys.executable, Path(__file__).with_name("signer.py"), panel, image, tools,
                           folder / name / "journey", journey], capture_output=True, text=True)
    why = [line for line in done.stderr.splitlines() if line.startswith(("journey.Failure:", "AssertionError:"))]
    caught = done.returncode == 1 and len(why) == 1 and says in why[0]
    print(f"{name}: {'caught' if caught else 'NOT CAUGHT'} by {journey}: {why[0][:160] if why else done.stdout[-300:]}",
          flush=True)
    return caught


def main():
    folder, panel, tools = Path(sys.argv[1]).resolve(), sys.argv[2], Path(sys.argv[3]).resolve()
    chosen = [fault for fault in FAULTS if not sys.argv[4:] or fault[0] in sys.argv[4:]]
    copy = folder / "signer"
    copy.mkdir(parents=True)
    packed = subprocess.run(["tar", "-C", SIGNER, "--exclude", "target", "-c", *PARTS], check=True, capture_output=True)
    subprocess.run(["tar", "-C", copy, "-x"], input=packed.stdout, check=True)
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = [pool.submit(check, folder, panel, tools, fault, build(folder, copy, fault)) for fault in chosen]
        caught = sum(result.result() for result in results)
    print(f"{caught} of {len(chosen)} faults caught")
    sys.exit(caught != len(chosen))


main()
