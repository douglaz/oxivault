#!/usr/bin/env python3
"""Build each changed image separately, then require the appropriate journey to detect it."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import shutil
import subprocess
import sys

from journey import Failure, journey

SIGNER = Path(__file__).resolve().parents[2]
OUT = Path(sys.argv[1]).resolve()
OPTION = ("lib.rs", "pub fn crash_now() -> ! {", "pub fn crash_now() -> ! {\n    write(0x4002_3C14, 0);")

# Each fingerprint describes the assertion that must fail, not a build or monitor error.
FAULTS = [
    ("wrong-panel", "otm8009a", "boot", "received setup for nt35510",
     [("display.rs", "panels::OTM8009A", "panels::NT35510")]),
    ("swapped-touch", "otm8009a", "touch", "expected 'Display'",
     [("touch.rs", "One(raw_y, 479 - raw_x)", "One(479 - raw_x, raw_y)")]),
    ("mirrored-touch", "otm8009a", "touch", "expected 'Display'",
     [("touch.rs", "One(raw_y, 479 - raw_x)", "One(799 - raw_y, 479 - raw_x)")]),
    ("no-refresh", "otm8009a", "boot", "expected 'Discovery trial'",
     [("display.rs", "write(LTDC + 0x24, 1);", "")]),
    ("sdram-refresh", "otm8009a", "boot", "SDRAM refresh",
     [("display.rs", "1292 << 1", "1200 << 1")]),
    ("endless-scanner-wait", "otm8009a", "absent", "expected 'No scanner'",
     [("scanner.rs", "if millis().wrapping_sub(since) >= ANSWER {", "if false {")]),
    ("option-write", "otm8009a", "crash-only", "Forbidden trial flash register write",
     [OPTION, ("lib.rs", "    protect_flash();", "")]),
    ("write-without-yes", "otm8009a", "deny", "exists without a successful confirmation",
     [("main.rs", "(Page::Card, true) => Page::Confirm,",
       "(Page::Card, true) => { write_card(); Page::Confirm },")]),
    ("accept-long-scan", "otm8009a", "overlong", "expected 'Scan too long'",
     [("scanner.rs", "*text.get_mut(self.length).ok_or(ScanError::TooLong)? = byte;",
       "if self.length == text.len() { return Ok(Some(self.length)); }\n                    text[self.length] = byte;")]),
    ("ignore-rng-failure", "otm8009a", "rng-failed", "expected 'Generator failed'",
     [("main.rs", "if board::random().is_some()", "if board::random().is_some() || true")]),
    ("watchdog-fed-in-hang", "otm8009a", "happy", "expected 'Discovery trial'",
     [("lib.rs", "    write(RESET_NOTE, WATCHDOG);\n    fatal()", "    loop { feed_watchdog(); idle(); }")]),
    ("mpu-canary", "otm8009a", "mpu-guard", None, [OPTION]),
]


def check(fault):
    name, panel, mode, expected, edits = fault
    root = OUT / name
    source = root / "signer"
    for component in ("disco", "files", "q", "scripts", "screen"):
        shutil.copytree(SIGNER / component, source / component, ignore=shutil.ignore_patterns("target"))
    for file, before, after in edits:
        path = source / "disco/src" / file
        text = path.read_text()
        if text.count(before) != 1 or before == after:
            raise ValueError(f"{name}: mutation no longer identifies one source location")
        path.write_text(text.replace(before, after))
    image = root / "image"
    log = root / "build.log"
    with log.open("wb") as sink:
        subprocess.run(
            ["sh", source / "scripts/disco-image.sh", image, "trial"],
            env=dict(os.environ, DISCO_TARGET=str(root / "target")),
            stdout=sink, stderr=subprocess.STDOUT, check=True,
        )
    try:
        journey(root / "journey", panel, image / "trial.bin", mode)
    except Failure as error:
        if expected and expected in str(error):
            print(f"{name}: detected ({error})", flush=True)
            return
        raise
    if expected:
        raise Failure(f"{name}: fault survived")
    result = "watchdog reset observed" if name.startswith("hang-") else "MPU fault observed and recovered"
    print(f"{name}: {result}", flush=True)


HANGS = [
    ("clock", "lib.rs", "    start_watchdog();\n", "    start_watchdog();\n    fatal();\n"),
    ("display", "display.rs", "        sdram()?;", "        loop { crate::idle(); }"),
    ("touch", "touch.rs", "pub fn fingers(&self) -> Result<Fingers, TouchError> {",
     "pub fn fingers(&self) -> Result<Fingers, TouchError> {\n        loop { crate::idle(); }"),
    ("card", "card.rs", "pub fn start() -> Result<Self, CardError> {",
     "pub fn start() -> Result<Self, CardError> {\n        loop { crate::idle(); }"),
    ("scanner", "scanner.rs", "pub fn start() -> Result<Self, ScanError> {",
     "pub fn start() -> Result<Self, ScanError> {\n        loop { crate::idle(); }"),
    ("rng", "lib.rs", "pub fn random() -> Option<[u32; 8]> {",
     "pub fn random() -> Option<[u32; 8]> {\n    loop { idle(); }"),
]
FAULTS.extend((f"hang-{name}", "otm8009a", f"hang-{name}", None, [(file, before, after)])
              for name, file, before, after in HANGS)
selected = set(sys.argv[2:])
if selected - {fault[0] for fault in FAULTS}:
    sys.exit("Unknown fault name")
with ThreadPoolExecutor(max_workers=3) as pool:
    list(pool.map(check, [fault for fault in FAULTS if not selected or fault[0] in selected]))
