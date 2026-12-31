"""Boot Krux, write the trial over it, then restore the original flash."""
import argparse
import hashlib
from pathlib import Path

import boot
from verify import PICTURES


def check(flash, out, judge, expected, seconds):
    boot.run_image(flash, out, seconds, judge=judge)
    if hashlib.sha256((out / "panel.ppm").read_bytes()).hexdigest() != expected:
        raise ValueError(f"Wrong page after loading {out.name}")


def replay(reference, trial, directory):
    original = reference.read_bytes()
    flash = bytearray(original)
    vendor_page = PICTURES["judge"]["disclaimer"]
    own_page = PICTURES["trial"]["start"]
    check(flash, directory / "krux-first", True, vendor_page, 12)
    payload = trial.read_bytes()
    trial_prefix = boot.trial_flash(payload)[:len(payload) + 37]
    flash[:len(trial_prefix)] = trial_prefix
    check(flash, directory / "trial", False, own_page, 0.85)
    flash[:] = original
    check(flash, directory / "krux-back", True, vendor_page, 12)
    assert (directory / "krux-first/flash.bin").read_bytes() == (directory / "krux-back/flash.bin").read_bytes()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("reference", "trial", "directory"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    replay(args.reference.resolve(), args.trial.resolve(), args.directory.resolve())
