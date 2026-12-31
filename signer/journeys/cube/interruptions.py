"""Cut board power or pull the card at steps of one FAT32 save."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import re
import shutil
import struct
import subprocess

import boot
from verify import CARD_SIZE, PARTITION, PICTURES, Steps, card_file, check_files, run_trial


# Block order is data, backup FAT, primary FAT, staged directory, published
# directory, FSInfo. The wire count starts with the CMD24 opcode, at byte 1.
# The optional prefix conservatively models a torn sector during programming.
POINTS = {
    "data-command": (1, 1, 0),
    "data-argument": (1, 4, 0),
    "data-token": (1, 9, 0),
    "data-middle": (1, 265, 0),
    "data-crc": (1, 522, 0),
    "data-response": (1, 524, 0),
    "data-busy": (1, 525, 0),
    "data-durable": (1, 526, 0),
    "backup-fat-data": (2, 265, 0),
    "backup-fat-busy": (2, 526, 0),
    "primary-fat-crc": (3, 523, 0),
    "primary-fat-torn": (3, 525, 16),
    "directory-stage": (4, 526, 0),
    "directory-crc": (5, 523, 0),
    "directory-torn-hidden": (5, 525, 65),
    "directory-torn-visible": (5, 525, 97),
    "directory-durable": (5, 526, 0),
    "fsinfo-command": (6, 4, 0),
    "fsinfo-busy": (6, 527, 0),
}
BINARY = bytes(range(256)) * 5


def layout(path):
    with path.open("rb") as image:
        image.seek(PARTITION * 512)
        bpb = image.read(512)
    primary = PARTITION + struct.unpack_from("<H", bpb, 14)[0]
    fat_size = struct.unpack_from("<I", bpb, 36)[0]
    root = primary + bpb[16] * fat_size
    notes = PARTITION + struct.unpack_from("<H", bpb, 48)[0]
    return primary, primary + fat_size, root, notes


def replay(flash, card, out, mode, point=None):
    path = out.with_suffix(".img")
    shutil.copyfile(card, path)
    part = f"{path}@@{PARTITION * 512}"
    setup = [f'cube_insert_card @{path} {CARD_SIZE}']
    steps = Steps(out)
    for _ in range(4):
        steps.press(11, 0.12, 0.07)
    steps.press(10)
    steps.picture("confirm")
    if point:
        block, byte, prefix = POINTS[point]
        steps.commands.append(f"cube_interrupt_write {block} {byte} {prefix} {str(mode == 'cut').lower()}")
    steps.press(10, 1.6)
    if mode == "cut":
        steps.picture("result", "start")
    elif mode == "control":
        steps.picture("result", "saved")
    log = run_trial(flash, out, setup, steps.commands)

    visible = mode == "control" or point in ("directory-torn-visible", "directory-durable",
                                          "fsinfo-command", "fsinfo-busy")
    expected_entries = {b"::/keep.txt", b"::/more/"}
    if visible:
        expected_entries.add(b"::/trial.txt")
    if set(check_files(part, visible)) != expected_entries:
        raise ValueError(f"{out.name}: card directory changed unexpectedly")
    if subprocess.check_output(["mtype", "-i", part, "::MORE/BYTES.BIN"]) != BINARY:
        raise ValueError(f"{out.name}: nested file changed")

    steps.check(out.name)
    if mode == "pull":
        digest = hashlib.sha256((out / "panel.ppm").read_bytes()).hexdigest()
        expected = ["removed", "save-no-answer"]
        if visible:
            expected.append("saved")
        if digest not in {PICTURES["trial"][page] for page in expected}:
            raise ValueError(f"{out.name}: no final save result on the panel")

    if not point:
        writes = re.findall(r"SD write (\d+), sector (\d+)", log)
        return [int(sector) for _, sector in writes]
    match = re.search(r"SD (power cut|removal) at write (\d+), byte (\d+), sector (\d+), prefix (\d+)", log)
    if match is None:
        raise ValueError(f"{out.name}: planned interruption did not fire")
    actual_mode, actual_block, actual_byte, sector, actual_prefix = match.groups()
    if (actual_mode == "power cut") != (mode == "cut") or (
            int(actual_block), int(actual_byte), int(actual_prefix)) != POINTS[point]:
        raise ValueError(f"{out.name}: interruption fired at the wrong point")
    return int(sector), "whole" if visible else "absent"


def run(source, out):
    out.mkdir(parents=True)
    flash = boot.trial_flash(source.read_bytes())
    card = out / "card.img"
    partition = card_file(card)
    subprocess.run(["mmd", "-i", partition, "::MORE"], check=True)
    subprocess.run(["mcopy", "-i", partition, "-", "::MORE/BYTES.BIN"], input=BINARY, check=True)
    sectors = replay(flash, card, out / "control", "control")
    primary, backup, root, notes = layout(card)
    if len(sectors) != 6 or sectors[0] <= root or sectors[1:] != [backup, primary, root, root, notes]:
        raise ValueError(f"Unexpected save block order: {sectors}")

    def check(case):
        mode, point = case
        sector, result = replay(flash, card, out / f"{mode}-{point}", mode, point)
        block, wire, prefix = POINTS[point]
        # The sector address is incomplete until the fifth command byte.
        if wire >= 5 and sector != sectors[block - 1]:
            raise ValueError(f"{mode}-{point}: wrong sector {sector}")
        return f"{mode}\t{point}\t{block}\t{wire}\t{prefix}\t{sectors[block - 1]}\t{result}"

    with ThreadPoolExecutor(max_workers=2) as workers:
        cases = [(mode, point) for point in POINTS for mode in ("pull", "cut")]
        results = workers.map(check, cases)
        with (out / "results.tsv").open("w") as report:
            print("mode\tpoint\tblock\twire-byte\tprefix\tsector\ttrial.txt", file=report)
            for result in results:
                print(result, file=report, flush=True)
    print(f"Checked {len(cases)} interruptions across {len(sectors)} save blocks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    run(args.trial.resolve(), args.directory.resolve())
