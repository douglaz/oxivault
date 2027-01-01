"""Prepare flash images and boot the Maix Cube in Renode."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
RELEASE = "krux-v26.11.0"
DIGEST = "e0227a8b692be28d9c906e3caa5ff700054e38ed1307c4c8cb95be4f39b1926a"
KEY_DIGEST = "a4d49415dadb858e7211e0668586d79227986f54183b32f62ab1ae61b4a3a8d5"
FLASH_SIZE = 16 * 1024 * 1024
BOOT_LIMIT = 0x600000


def verified_release(reference):
    archive = reference / f"{RELEASE}.zip"
    sums = reference / "SHA256SUMS"
    key = reference / "selfcustody.pem"
    der = subprocess.check_output(["openssl", "pkey", "-pubin", "-in", key, "-outform", "DER"])
    if hashlib.sha256(der).hexdigest() != KEY_DIGEST:
        raise ValueError("Wrong Krux release key")
    subprocess.run(["openssl", "dgst", "-sha256", "-verify", key, "-signature",
                    reference / "SHA256SUMS.sig", sums], check=True)
    release = archive.read_bytes()
    if sums.read_text().split() != [DIGEST, archive.name] or hashlib.sha256(release).hexdigest() != DIGEST:
        raise ValueError("Wrong Krux release checksum")
    return release


def krux_flash(release):
    with zipfile.ZipFile(io.BytesIO(release)) as bundle:
        package = bundle.read(f"{RELEASE}/maixpy_cube/kboot.kfpkg")
    flash = bytearray(b"\xff" * FLASH_SIZE)
    end = 0
    with zipfile.ZipFile(io.BytesIO(package)) as files:
        for entry in json.loads(files.read("flash-list.json"))["files"]:
            start = entry["address"]
            data = files.read(entry["bin"])
            if entry["sha256Prefix"]:
                data = plain_image(data)
            if not end <= start < start + len(data) <= FLASH_SIZE:
                raise ValueError("Overlapping or out-of-range kflash entry")
            end = start + len(data)
            flash[start:end] = data
    return flash


def rom_load(flash):
    """The unencrypted flash path of the mask ROM, up to its jump to SRAM."""
    flag, size = struct.unpack_from("<BI", flash)
    end = size + 5
    if flag != 0 or not 0 < size <= BOOT_LIMIT or end + 32 > len(flash):
        raise ValueError("Invalid plain K210 boot image")
    if hashlib.sha256(flash[:end]).digest() != flash[end:end + 32]:
        raise ValueError("Bad K210 boot image digest")
    return flash[5:end]


def plain_image(payload):
    image = struct.pack("<BI", 0, len(payload)) + payload
    return image + hashlib.sha256(image).digest()


def trial_flash(payload):
    return plain_image(payload).ljust(FLASH_SIZE, b"\xff")


def commands(flash, directory, judge=False, platform="board.repl"):
    """What makes a board with this flash, in a new folder."""
    directory.mkdir(parents=True, exist_ok=False)
    (directory / "flash.bin").write_bytes(flash)
    (directory / "first-stage.bin").write_bytes(rom_load(flash))
    return [
        "emulation SetGlobalAdvanceImmediately true",
        f"include @{HERE / 'Sysctl.cs'}",
        f"include @{HERE / 'Watchdog.cs'}",
        f"include @{HERE / 'Dma.cs'}",
        f"include @{HERE / 'Flash.cs'}",
        f"include @{HERE / 'Sha.cs'}",
        f"include @{HERE / 'Pins.cs'}",
        f"include @{HERE / 'GpioHs.cs'}",
        f"include @{HERE / 'Gpio.cs'}",
        f"include @{HERE / 'Camera.cs'}",
        f"include @{HERE / 'I2c.cs'}",
        f"include @{HERE / 'Spi.cs'}",
        f"include @{HERE / 'Panel.cs'}",
        f"include @{HERE / 'Card.cs'}",
        'mach create "cube"',
        f"machine LoadPlatformDescription @{HERE / platform}",
        "sysbus.dma Attach 0x54000060 6 7 sysbus.flash",
        "sysbus.dma Attach 0x53000060 2 3 sysbus.spi1",
        "sysbus.dma Attach 0x52000060 0 1 sysbus.spi0",
        *(["sysbus.flash AllowProgramForJudge"] if judge else []),
        f"sysbus.flash LoadFlash @{directory / 'flash.bin'}",
        f"sysbus LoadBinary @{directory / 'first-stage.bin'} 0x80000000",
        "sysbus.hart0 SetRegister 2 0x80600000",
        "sysbus.hart1 SetRegister 2 0x805f8000",
        "sysbus.hart0 PC 0x80000000",
        "sysbus.hart1 PC 0x80000000",
        f"include @{HERE / 'Rom.py'}",
        *(["cube_rom_console"] if judge else
          [f"cube_trial_reset @{directory / 'first-stage.bin'}"]),
        f"sysbus.uart CreateFileBackend @{directory / 'serial.log'}",
    ]


def run_image(flash, directory, seconds, monitor=(), after=(), judge=False):
    prepare = commands(flash, directory, judge)
    temp = directory / "tmp"
    temp.mkdir()
    script = directory / "boot.resc"
    script.write_text("\n".join([
        *prepare,
        *monitor,
        f'emulation RunFor "{seconds}"',
        *after,
        f"cube_save_picture @{directory / 'panel.ppm'}",
        "sysbus.hart1 PC",
        'echo "BOOT PROBE COMPLETE"',
        "quit",
        "",
    ]))
    log = directory / "renode.log"
    with log.open("wb") as output:
        result = subprocess.run(
            ["renode", "--disable-gui", "--console", "--plain", "-P", "-1",
             "--config", directory / "renode.config", script],
            cwd=temp, env=dict(os.environ, TMPDIR=str(temp), XDG_CONFIG_HOME=str(temp), DOTNET_EnableDiagnostics="0"),
            stdin=subprocess.DEVNULL, stdout=output, stderr=subprocess.STDOUT,
        )
    contents = log.read_text(errors="replace")
    if (result.returncode or "BOOT PROBE COMPLETE" not in contents
            or re.search(r"\[ERROR\]|There was an error executing command|Could not compile assembly|No such command or device", contents)):
        raise SystemExit(f"Cube boot probe failed. See {log}")
    if not judge and ("non existing peripheral" in contents or (directory / "serial.log").stat().st_size):
        raise SystemExit(f"Trial touched an unmapped register or wrote to the serial console. See {log}")
    print(f"Boot probe completed. See {log}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("flash", type=Path, nargs="?")
    args = parser.parse_args()
    release = verified_release(args.reference)
    if args.flash is not None:
        args.flash.write_bytes(krux_flash(release))
