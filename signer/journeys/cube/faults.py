"""Show that Cube image checks and journeys reject individual trial defects."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess

from verify import verify


SIGNER = Path(__file__).resolve().parents[2]
FAULTS = {
    "flash": ("start.s", "    csrw mie, zero", "    li t2, 0x54000000\n    sw zero, 0(t2)\n    csrw mie, zero",
              None, "Forbidden peripheral address"),
    "otp": ("start.s", "    csrw mie, zero", "    li t2, 0x50420000\n    sw zero, 0(t2)\n    csrw mie, zero",
            None, "Forbidden peripheral address"),
    "colors": ("main.rs", "0xf800", "0x001f", "no-card", "different pixels in colors"),
    "axes": ("display.rs", "lcd.command(0x36, &[0x60])", "lcd.command(0x36, &[0x20])",
             "no-card", "different pixels in"),
    "double-press": ("lib.rs", "sample & !self.stable", "sample", "no-card", "different pixels in"),
    "unbounded-wait": ("main.rs", "let mut lcd = Display::open()", "board::hang();\n    let mut lcd = Display::open()",
                       "no-card", "LCD has no visible frame"),
    "second-hart": ("start.s", "    bnez t0, .Lpark", "    bnez t0, .Lbusy",
                    "no-card", "Second hart did not park"),
    "pll-unlocked": ("lib.rs", "    let flags = read(SYSCTL, 0x60);",
                     "    change(SYSCTL, 0x20, 1, 0);\n    change(SYSCTL, 8, 0, 1 << 20);\n"
                     "    change(SYSCTL, 8, 1 << 20, 0);\n    change(SYSCTL, 0x20, 0, 1);\n"
                     "    let flags = read(SYSCTL, 0x60);",
                     "no-card", "SYSCTL selected PLL0 before lock"),
    "mtime-divider": ("lib.rs", "aclk / 50", "aclk / 100", "clock", "different pixels in after-short-press"),
    "watchdog": ("lib.rs", "write(WDT, 0, 1);", "write(WDT, 0, 0);",
                 "resets", "different pixels in restarted-watchdog"),
    "panel-off": ("display.rs", "lcd.command(0x29, &[])", "lcd.command(0x28, &[])",
                  "no-card", "LCD has no visible frame"),
    "panel-reset": ("display.rs", "output(37, RESET, false)", "output(37, RESET, true)",
                    "no-card", "LCD command 0x01 interrupted data"),
    "no-confirmation": ("main.rs", "ENTER if page == 3 && confirm", "ENTER if page == 3",
                         "deny", "Trial file appeared"),
}


def run(name, root):
    path, original, broken, journey, detector = FAULTS[name]
    output = root / name
    source = output / "signer"
    for folder in ("cube", "files", "screen/font", "scripts"):
        shutil.copytree(SIGNER / folder, source / folder, ignore=shutil.ignore_patterns("target", "__pycache__"))
    changed = source / "cube/src" / path
    text = changed.read_text()
    if text.count(original) != 1:
        raise ValueError(f"{name}: mutation site changed")
    text = text.replace(original, broken)
    if name == "second-hart":
        text += "\n.Lbusy:\n    addi t1, t1, 1\n    j .Lbusy\n"
    changed.write_text(text)
    image = output / "image"
    build = subprocess.run(["sh", source / "scripts/cube-image.sh", image, "trial"], capture_output=True, text=True)
    (output / "build.log").write_text(build.stdout + build.stderr)
    if journey is None:
        if build.returncode and detector in build.stderr:
            print(f"ok    fault {name}")
            return
        raise ValueError(f"{name}: wrong build result. See {output / 'build.log'}")
    build.check_returncode()
    evidence = output / "evidence"
    try:
        verify(journey, image / "trial.bin", evidence)
    except (ValueError, SystemExit) as error:
        log = evidence / "renode.log"
        contents = log.read_text(errors="replace") if log.exists() else ""
        if detector in str(error) or re.search(r"\[ERROR\].*" + re.escape(detector), contents):
            print(f"ok    fault {name}")
            return
        raise
    raise ValueError(f"{name}: the defective image passed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("faults", choices=tuple(FAULTS), nargs="+")
    args = parser.parse_args()
    for fault in args.faults:
        run(fault, args.directory.resolve())
