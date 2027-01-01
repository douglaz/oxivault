"""Pixel and card checks for the Maix Cube firmware."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

import boot


CARD_SIZE = 64 * 1024 * 1024
PARTITION = 2048
KEEP = b"Maix Cube disposable read fixture\r\n"
TRIAL = b"Sipeed Maix Cube card trial\r\n"
HERE = Path(__file__).resolve().parent
PICTURES = json.loads((HERE / "pictures.json").read_text())


class Steps:
    def __init__(self, out, judge=False):
        self.out = out
        self.judge = judge
        self.commands = []
        self.pictures = {}

    def press(self, pad, settle=None, down=None):
        if down is None:
            down = 0.75 if self.judge else 0.12
        delay = settle if settle is not None else (1.04 if self.judge else 0.24)
        self.commands.extend([
            f"sysbus.gpiohs Button {pad} true", f'emulation RunFor "{down}"',
            f"sysbus.gpiohs Button {pad} false", f'emulation RunFor "{delay}"',
        ])

    def picture(self, name, expected=None):
        self.pictures[name] = expected or name
        self.commands.append(f"cube_save_picture @{self.out / (name + '.ppm')}")

    def check(self, kind):
        golden = PICTURES["judge" if self.judge else "trial"]
        for name, expected in self.pictures.items():
            path = self.out / (name + ".ppm")
            if hashlib.sha256(path.read_bytes()).hexdigest() != golden[expected]:
                raise ValueError(f"{kind}: different pixels in {name}")


def empty_card(path):
    """A card with one partition, and where mtools finds that."""
    mbr = bytearray(512)
    mbr[446:462] = struct.pack(
        "<B3sB3sII", 0, b"\xfe\xff\xff", 0x0c, b"\xfe\xff\xff", PARTITION,
        CARD_SIZE // 512 - PARTITION,
    )
    mbr[510:512] = b"\x55\xaa"
    with path.open("wb") as file:
        file.write(mbr)
        file.truncate(CARD_SIZE)
    subprocess.run(["mkfs.fat", "-F32", f"--offset={PARTITION}", "-i", "42424242", path],
                   check=True, stdout=subprocess.DEVNULL)
    return f"{path}@@{PARTITION * 512}"


def card_file(path):
    partition = empty_card(path)
    subprocess.run(["mcopy", "-i", partition, "-", "::KEEP.TXT"], input=KEEP, check=True)
    return partition


def qr_frame(path):
    source = (HERE / "camera-qr.txt").read_text().splitlines()
    width, height, scale = 320, 240, 5
    size = len(source) * scale
    frame = bytearray(b"\xff" * width * height * 3)
    for y in range(size):
        for x in range(size):
            if source[y // scale][x // scale] == "1":
                start = ((y + (height - size) // 2) * width + x + (width - size) // 2) * 3
                frame[start:start + 3] = bytes(3)
    path.write_bytes(frame)


def judge_steps(steps, kind):
    steps.picture("disclaimer")
    steps.press(10)
    steps.picture("acknowledge")
    steps.press(10, 1.2)
    steps.picture("login")
    if kind == "judge-card":
        for _ in range(3):
            steps.press(16)
        steps.press(10)
        steps.press(16)
        steps.press(10)
        steps.press(10, 1.6)
        steps.picture("card-status")
        steps.press(10, 1.2)
        steps.picture("card-files")
    else:
        steps.press(10)
        steps.picture("load-mnemonic")
        steps.press(10, 3)
        picture = steps.out.with_name(steps.out.name + "-camera.rgb")
        qr_frame(picture)
        steps.commands.extend([f"sysbus.dvp LoadRgb @{picture} 320 240", 'emulation RunFor "1.2"'])
        steps.picture("scan-result")


def trial_steps(steps, kind):
    steps.picture("start")
    if kind == "resets":
        steps.press(11)
        steps.picture("crash")
        steps.press(10)
        steps.press(10, 1.1)
        steps.picture("restarted-crash")
        steps.press(11)
        steps.press(11)
        steps.picture("watchdog")
        steps.press(10)
        steps.press(10, 3.6)
        steps.picture("restarted-watchdog")
        return

    if kind == "clock":
        steps.press(16, down=0.015)
        steps.picture("after-short-press", "start")
        steps.press(16, down=0.040)
        steps.picture("colors")
        return

    if kind == "hung-panel":
        steps.commands.append("sysbus.spi0 Stall")
        steps.press(16, 3.6)
        steps.picture("restarted-watchdog")
        return

    steps.press(16)
    steps.picture("colors")
    steps.press(16)
    steps.picture("buttons")
    for pad in (10, 11, 16):
        steps.press(pad)
    steps.picture("buttons-finished")
    steps.press(16, 0.7)
    with_card = kind in ("trial-card", "deny", "hung-card")
    steps.picture("card", "card" if with_card else "no-card")
    if with_card:
        steps.press(10)
        steps.picture("confirm")
        if kind != "deny":
            if kind == "hung-card":
                steps.commands.append("cube_stall_card")
            # Include the FAT reads and their checksums before the write times out.
            steps.press(10, 1.5 if kind == "hung-card" else 1)
            steps.picture("saved", "save-no-answer" if kind == "hung-card" else "saved")
    steps.press(16)
    steps.picture("power", "silent-power" if kind == "silent-power" else "power")


def run_trial(flash, out, setup, commands):
    # Every start finds the panel as a restart in the middle of drawing leaves it.
    boot.run_image(flash, out, 0.85, ["cube_half_command", *setup], commands)
    log = (out / "renode.log").read_text(errors="replace")
    hart1 = log.split("BOOT PROBE COMPLETE", 1)[0].strip().splitlines()[-1].strip()
    if hart1 not in ("0x80000050", "0x80000054", "0x1004", "0x1008"):
        raise ValueError(f"Second hart did not park: {hart1}")
    return log


def check_files(partition, expected):
    if subprocess.check_output(["mtype", "-i", partition, "::KEEP.TXT"]) != KEEP:
        raise ValueError("Existing card file changed")
    listing = subprocess.check_output(["mdir", "-b", "-i", partition, "::"]).lower().splitlines()
    written = b"::/trial.txt" in listing
    if written and subprocess.check_output(["mtype", "-i", partition, "::trial.txt"]) != TRIAL:
        raise ValueError("Trial file is incomplete or different")
    if expected is True and not written:
        raise ValueError("Trial file is missing")
    if expected is False and written:
        raise ValueError("Trial file appeared without a successful confirmation")
    return listing


KINDS = ("judge-card", "judge-camera", "trial-card", "deny", "no-card",
         "silent-power", "hung-panel", "hung-card", "clock", "resets")


def verify(kind, source, out):
    judge = kind.startswith("judge-")
    steps = Steps(out, judge)
    setup = []
    partition = None
    if judge or kind in ("trial-card", "deny", "hung-card"):
        path = out.with_suffix(".img")
        partition = card_file(path)
        setup.append(f'cube_insert_card @{path} {CARD_SIZE}')
    if kind == "silent-power":
        setup.append("sysbus.i2c0 Stall")
    if kind == "clock":
        # Start the trial with ACLK at 195 MHz, half of the ROM handoff rate.
        setup.append("sysbus WriteDoubleWord 0x50440020 0x24b")
    if judge:
        judge_steps(steps, kind)
        boot.run_image(source.read_bytes(), out, 12, setup, steps.commands, judge=True)
    else:
        trial_steps(steps, kind)
        log = run_trial(boot.trial_flash(source.read_bytes()), out, setup, steps.commands)
        if kind == "hung-panel" and log.count("Watchdog 0 reset") != 1:
            raise ValueError("Panel hang did not cause one watchdog restart")
    if partition is not None:
        check_files(partition, kind == "trial-card")
    steps.check(kind)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=KINDS)
    parser.add_argument("source", type=Path)
    parser.add_argument("directory", type=Path)
    options = parser.parse_args()
    verify(options.kind, options.source.resolve(), options.directory.resolve())
