#!/usr/bin/env python3
"""Headless journeys. Assertions read the panel pictures and card left by Renode."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
FONT = (HERE.parents[1] / "screen/font/body.bin").read_bytes()
OFFICIAL = "b46b6b3ea256bc9f9d4da4250c0d6ffdfc1800cbb44a8845810e045c5e8cae01"
CARD_SIZE = 32 * 1024 * 1024
SENTINEL = b"Original Discovery card file.\n"
# Seconds of the clock on the wall after which Renode hangs. A busy machine may need many minutes.
HANG = 3600


class Failure(Exception):
    """An observed result differed from the journey's expectation."""


def require(condition, message):
    if not condition:
        raise Failure(message)


class Picture:
    def __init__(self, path):
        require(path.is_file(), f"{path.name}: no panel frame")
        magic, shape, depth, self.pixels = path.read_bytes().split(b"\n", 3)
        self.width, self.height = map(int, shape.split())
        require(
            magic == b"P6" and depth == b"255" and len(self.pixels) == self.width * self.height * 3,
            f"{path.name}: damaged frame",
        )
        self.name = path.name

    def pixel(self, x, y):
        offset = (y * self.width + x) * 3
        return tuple(self.pixels[offset : offset + 3])

    def text(self, label, x=44, y=40, scale=2, color=(255, 255, 255)):
        matched = mismatched = 0
        for i, letter in enumerate(label.encode("ascii")):
            for row in range(32):
                start = (letter - 32) * 64 + row * 2
                bits = int.from_bytes(FONT[start : start + 2], "big")
                for column in range(15):
                    actual = self.pixel(x + (i * 15 + column) * scale, y + row * scale)
                    ink = bool(bits & (0x8000 >> column))
                    on_color = all(abs(a - b) < 12 for a, b in zip(actual, color))
                    if ink:
                        matched += on_color
                    mismatched += on_color != ink
        require(matched > 20 and mismatched == 0, f"{self.name}: expected {label!r}, {mismatched} pixels differ")


class Board:
    def __init__(self, directory, panel, trial=True, touch=None):
        self.directory = directory
        directory.mkdir(parents=True, exist_ok=True)
        platform = HERE / "board.repl"
        if trial:
            # The clock that Specter sets is 180 MHz, and ours 168.
            platform = directory / "board.repl"
            text = (HERE / "board.repl").read_text()
            platform.write_text(text.replace(": 180000000", ": 168000000").replace("Mips: 180", "Mips: 168"))
        self.commands = [
            # As fast as this machine can, not as slow as the board.
            "emulation SetGlobalAdvanceImmediately true",
            *(f"include @{HERE / source}.cs" for source in ("DiscoSoc", "Watchdog", "Display", "Touch", "Scanner", "Card")),
            'mach create "disco"',
            f"machine LoadPlatformDescription @{platform}",
            "sysbus.iwdg Flag sysbus.rcc",
            f'sysbus.dsi SetPanel "{panel}"',
            f"sysbus.flashctl Trial {str(trial).lower()}",
            f"sysbus.dsi Strict {str(trial).lower()}",
        ]
        if trial:
            # RM0386, RCC_PLLCFGR: "PLLR = 0 and 1: wrong configuration". Specter's bootloader writes 0.
            self.commands.append(
                "sysbus SetHookBeforePeripheralWrite sysbus.rcc "
                '"if offset == 4 and value >> 28 & 7 < 2: self.ErrorLog(\'Wrong PLLR in 0x{0:X}\', value)"'
            )
        touch = touch if touch is not None else (0x38, 0xD8) if panel == "nt35510" else (0x2A, 0x11)
        if touch:
            address, id_byte = touch
            self.commands.append(
                f'machine LoadPlatformDescriptionFromString "touch: Input.DiscoTouch @ i2c1 {address} {{ id: {id_byte} }}"'
            )

    def command(self, line):
        self.commands.append(line)

    def load(self, image):
        self.command(f"sysbus LoadBinary @{image} 0x08000000")
        self.command("sysbus.cpu VectorTableOffset 0")

    def run_for(self, seconds=0.24):
        self.command(f'emulation RunFor "{seconds}"')

    def move(self, x, y):
        self.command(f"sysbus.i2c1.touch Move {x} {y}")

    def touch(self, x=570, y=397):
        self.move(x, y)
        self.command("sysbus.i2c1.touch Press")
        self.run_for()
        self.command("sysbus.i2c1.touch Release")
        self.run_for()

    def picture(self, name, wait=0):
        if wait:
            self.run_for(wait)
        path = self.directory / f"{name}.ppm"
        self.command(f"sysbus.dsi SavePicture @{path}")
        return path

    def card(self):
        card = self.directory / "card.img"
        with card.open("wb") as file:
            file.truncate(CARD_SIZE)
        subprocess.run(["mkfs.fat", "-F", "16", "-i", "80A04690", card], check=True, stdout=subprocess.DEVNULL)
        source = self.directory / "KEEP.TXT"
        source.write_bytes(SENTINEL)
        subprocess.run(["mcopy", "-i", card, source, "::KEEP.TXT"], check=True)
        self.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")
        return card

    def execute(self, allowed_error=None):
        script = self.directory / "run.resc"
        script.write_text("\n".join(self.commands + ['echo "JOURNEY COMPLETE"', "quit", ""]))
        log = self.directory / "renode.log"
        # Renode's portable runtime and C# compiler keep all temporary files with this journey. So does Renode its
        # history of commands, which runs side by side would otherwise write into one file.
        temp = self.directory / "tmp"
        temp.mkdir(exist_ok=True)
        env = dict(os.environ, TMPDIR=str(temp), XDG_CONFIG_HOME=str(temp), DOTNET_EnableDiagnostics="0")
        with log.open("wb") as sink:
            result = subprocess.run(
                ["renode", "--disable-gui", "--console", "--plain", "-P", "-1",
                 "--config", str(self.directory / "renode.config"), str(script)],
                cwd=temp, env=env, stdin=subprocess.DEVNULL, stdout=sink, stderr=subprocess.STDOUT,
                timeout=HANG, check=False,
            )
        contents = log.read_text(errors="replace")
        require(result.returncode == 0 and "JOURNEY COMPLETE" in contents, f"Renode did not complete. See {log}")
        require("There was an error executing command" not in contents, f"Monitor command failed. See {log}")
        errors = re.findall(r"\[ERROR\] ([^\n]+)", contents)
        require(not any(not allowed_error or allowed_error not in error for error in errors), f"{log}: {errors[:5]}")
        return contents


def card_files(path, result):
    read = lambda name: subprocess.run(["mtype", "-i", path, f"::{name}"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    keep = read("KEEP.TXT")
    require(keep.returncode == 0 and keep.stdout == SENTINEL, "Original file changed")
    trial = read("trial.txt")
    if result == "saved":
        require(trial.returncode == 0 and trial.stdout == b"STM32F469I-DISCO card trial\r\n", "Wrong trial file")
    else:
        require(trial.returncode != 0, "Trial file exists without a successful confirmation")


def verify_title(path, title):
    picture = Picture(path)
    require((picture.width, picture.height) == (800, 480), f"{path.name}: wrong dimensions")
    picture.text(title)
    return picture


def basics(board, image):
    board.load(image)
    return board.picture("01-board", 1.6)


def card_page(board):
    for _ in range(3):
        board.touch()
    return board.picture("04-card")


def scan_page(board):
    card_page(board)
    board.touch(200)
    return board.picture("06-scanner", 0.8)


def journey(directory, panel, image, mode):
    touch = {"touch-silent": (), "touch-cd": (0x38, 0xCD), "touch-other": (0x2A, 0x55)}.get(mode)
    board = Board(directory, panel, touch=touch)
    card = board.card() if mode in {"happy", "deny", "pulled", "power-cut"} else None
    if mode.startswith("hang-"):
        board.load(image)
        board.run_for(1.6)
        if mode == "hang-card":
            card_page(board)
        if mode in {"hang-scanner", "hang-rng"}:
            scan_page(board)
        if mode == "hang-rng":
            board.touch()
        board.run_for(5.7)
        recovered = None if mode in {"hang-clock", "hang-display"} else board.picture("recovered")
        contents = board.execute()
        require("Watchdog reset triggered!" in contents and contents.count("Setting initial values") >= 2,
                f"{mode}: watchdog did not restart the processor")
        if recovered:
            verify_title(recovered, "Discovery trial")
        return
    if mode.startswith(("silent-", "strange-")):
        how, *questions = mode.split("-")
        board.command(f'sysbus.dsi {how.title()} "{",".join(questions)}"')
    if mode == "no-lsi":
        # The low-speed clock never reports that it is ready. The watchdog has to be on by then.
        board.command('sysbus SetHookAfterPeripheralRead sysbus.rcc "if offset == 0x74: value &= ~2"')
    screen = basics(board, image)
    if mode in {"crash-only", "mpu-guard"}:
        scan_page(board)
        board.touch()
        board.touch()
        board.touch(200)
        first = board.picture("09-crash")
        board.touch()
        second = board.picture("10-crashed", 1.5)
        board.command('echo "CFSR"')
        board.command("sysbus ReadDoubleWord 0x40024008")
        contents = board.execute()
        verify_title(first, "Crash reset")
        verify_title(second, "Discovery trial").text("Reset after crash", y=264, scale=1)
        if mode == "mpu-guard":
            match = re.search(r"CFSR\s+0x([0-9a-fA-F]+)", contents)
            require(match and int(match[1], 16) & 2, "Option write did not fault in the MPU")
        return
    if mode == "touch-silent":
        board.execute()
        verify_title(screen, "Discovery trial").text("Touch unavailable", y=194, scale=1, color=(230, 50, 49))
        return
    if mode in {"boot", "no-lsi", "touch-cd", "touch-other"} or mode.startswith(("silent-", "strange-")):
        board.command('echo "ACCESS CONTROL"')
        board.command("sysbus.flashctl AccessControl")
        if touch:
            board.touch()
        moved = board.picture("02-colors")
        contents = board.execute()
        page = verify_title(screen, "Discovery trial")
        page.text(panel.upper(), y=180, scale=1)
        control = re.search(r"ACCESS CONTROL\s+(\w+)", contents)
        require(control and int(control[1], 0) == 0x705, "Flash caches and prefetch are not on")
        if touch:
            page.text("Touch chip %02X%02X" % touch, y=306, scale=1)
            verify_title(moved, "Display")
        return
    if mode in {"scan-factory", "scan-specter", "scan-one-speed"}:
        state = "specter" if mode == "scan-specter" else "factory"
        board.command(f'sysbus.usart6 State "{state}"')
        if mode == "scan-one-speed":
            board.command("sysbus.usart6 OneSpeed true")
        scan_page(board)
        # Specter's own setting for the time of one read is none, the factory's is three seconds.
        board.run_for(3.2)
        board.command('sysbus.usart6 SendText "DISCOVERY TRIAL"')
        scanned = board.picture("07-scan-read", 0.46)
        board.command('echo "SCANNER"')
        board.command("sysbus.usart6 CurrentBaud")
        board.command("sysbus.usart6 Saves")
        contents = board.execute()
        verify_title(scanned, "QR scanner").text("DISCOVERY TRIAL", y=238, scale=1)
        found = [int(word, 0) for word in re.search(r"SCANNER\s+(\w+)\s+(\w+)", contents).groups()]
        require(found == [9600 if mode == "scan-one-speed" else 115200, 0], f"Scanner speed and saves: {found}")
        return
    if mode in {"happy", "touch"}:
        if mode == "touch":
            board.command("sysbus.i2c1.touch Idle 255")
        board.touch()
        colors = board.picture("02-colors")
        board.touch()
        board.move(0, 0)
        board.command("sysbus.i2c1.touch Press")
        for x, y in [(0, 0), (799, 0), (799, 479), (0, 479), (385, 264)]:
            board.move(x, y)
            board.run_for()
        drawn = board.picture("03-touch-held")
        board.command("sysbus.i2c1.touch Release")
        released = board.picture("03-touch-released", 0.24)
        if mode == "touch":
            board.execute()
            verify_touch(colors, drawn, released)
            return
        board.touch()
        listing = board.picture("04-card")
    elif mode in {"deny", "pulled", "power-cut"}:
        listing = card_page(board)
    else:
        listing = None
    if listing is not None:
        board.touch()
        confirm = board.picture("05-confirm")
        if mode in {"pulled", "power-cut"}:
            board.command(f"sysbus.sd CutAfterWords 9 {'true' if mode == 'power-cut' else 'false'}")
        board.touch(200 if mode == "deny" else 570)
        outcome = board.picture("06-card-result", 1.5 if mode == "power-cut" else 0.8)
    if mode == "happy":
        if panel == "nt35510":
            board.command('sysbus.usart6 State "specter"')
        board.touch(200)
        board.run_for(0.8)
        board.command('sysbus.usart6 SendText "DISCOVERY TRIAL"')
        scanned = board.picture("07-scan-read", 0.46)
        board.touch()
        random = board.picture("08-random")
        board.touch()
        watchdog = board.picture("09-watchdog", 0.24)
        board.touch()
        restart = board.picture("10-watchdog-result", 4.8)
        for _ in range(3):
            board.touch()
        board.touch(200)
        board.touch()
        board.touch()
        board.touch(200)
        crash = board.picture("11-crash")
        board.touch()
        crashed = board.picture("12-crash-result", 1.5)
        board.command("sysbus ReadDoubleWord 0x40024008")
        board.command(f"sysbus.flash DumpBinary @{directory / 'flash.bin'} 0 2097152")
        board.execute()
        verify_title(screen, "Discovery trial").text(panel.upper(), y=180, scale=1)
        verify_touch(colors, drawn, released)
        verify_title(listing, "Card files").text("KEEP.TXT", y=158, scale=1)
        verify_title(confirm, "Write one file?")
        verify_title(outcome, "QR scanner").text("Card: trial.txt saved and read back", y=194, scale=1)
        verify_title(scanned, "QR scanner").text("DISCOVERY TRIAL", y=238, scale=1)
        verify_title(random, "Random generator").text("Generator passed", y=194, scale=1)
        verify_title(watchdog, "Watchdog reset")
        verify_title(restart, "Discovery trial").text("Reset by watchdog", y=264, scale=1)
        verify_title(crash, "Crash reset")
        verify_title(crashed, "Discovery trial").text("Reset after crash", y=264, scale=1)
        flash = (directory / "flash.bin").read_bytes()
        require(flash.startswith(image.read_bytes()) and len(set(flash[image.stat().st_size:])) <= 1, "Trial changed flash")
        card_files(card, "saved")
        return
    if mode in {"deny", "pulled", "power-cut"}:
        board.execute()
        card_files(card, "absent")
        verify_title(confirm, "Write one file?")
        if mode == "power-cut":
            verify_title(outcome, "Discovery trial")
        elif mode == "pulled":
            verify_title(outcome, "QR scanner").text("No card", y=194, scale=1)
        else:
            verify_title(outcome, "QR scanner")
        return
    if mode == "no-card":
        listing = card_page(board)
        board.execute()
        verify_title(listing, "Card files").text("No card", y=194, scale=1, color=(230, 50, 49))
        return
    if mode in {"absent", "wrong-speed", "garbled", "slow", "overlong", "rng-failed"}:
        if mode in {"absent", "wrong-speed"}:
            board.command(f"sysbus.usart6 SetBaud {0 if mode == 'absent' else 38400}")
        waiting = scan_page(board)
        board.run_for(0.6)
        if mode == "rng-failed":
            board.command('sysbus SetHookAfterPeripheralRead sysbus.rng "if offset == 4: value = 0x20"')
            board.touch()
            bad = board.picture("07-random-failed")
            board.execute()
            verify_title(bad, "Random generator").text("Generator failed", y=194, scale=1)
            return
        if mode == "garbled":
            board.command("sysbus.usart6 SendGarbage")
        if mode == "slow":
            board.command('sysbus.usart6 SendText "A SLOW CODE" 700')
        if mode == "overlong":
            board.command('sysbus.usart6 SendText "' + "A" * 81 + '"')
        result = {
            "absent": "No scanner", "wrong-speed": "No scanner", "garbled": "Scan unreadable",
            "slow": "Scan timed out", "overlong": "Scan too long",
        }[mode]
        bad = board.picture("07-scan-result", 1.55 if mode == "slow" else 0.6)
        board.execute()
        verify_title(waiting, "QR scanner")
        verify_title(bad, "QR scanner").text(result, y=194, scale=1, color=(230, 50, 49))
        return
    raise ValueError(mode)


def verify_touch(colors, held, released):
    picture = verify_title(colors, "Display")
    for x, y in [(0, 0), (799, 0), (0, 479), (799, 479)]:
        require(picture.pixel(x, y) == (255, 255, 255), "Missing display border")
    for x, expected in [(85, (255, 0, 0)), (260, (0, 255, 0)), (450, (0, 0, 255)), (620, (255, 255, 255))]:
        require(picture.pixel(x, 180) == expected, "Display bar color or channel order is wrong")
    track = verify_title(held, "Touch")
    up = verify_title(released, "Touch")
    require(track.pixel(385, 264) != up.pixel(385, 264), "Finger marker missing or retained after release")
    for x, y in [(15, 15), (784, 15), (784, 464), (15, 464)]:
        r, g, b = track.pixel(x, y)
        require(g > r + 80 and g > b + 50, f"Corner at {x},{y} did not turn green")


def vendor_round_trip(directory, trial):
    official = Path(os.environ["DISCO_OFFICIAL"]).resolve()
    require(hashlib.sha256(official.read_bytes()).hexdigest() == OFFICIAL, "Wrong Specter release")
    board = Board(directory, "otm8009a", trial=False)
    card = board.card()
    # The vendor probes an optional QSPI part's command set before falling back to the
    # Discovery part. Keep all other device errors visible.
    board.command("logLevel 2 sysbus.flashctl")
    board.load(official)
    protection = board.picture("01-specter-protection", 5)
    board.command("machine Reset")
    first = board.picture("02-specter-pin", 4.1)
    board.command("echo \"CARD READ BLOCKS\"")
    board.command("sysbus.sd BlockReads")
    # The first grid position is always a digit, even with shuffled digits.
    board.command("sysbus.i2c1.touch MovePortrait 81 280")
    board.command("sysbus.i2c1.touch Press")
    board.run_for()
    board.command("sysbus.i2c1.touch Release")
    touched = board.picture("03-specter-touch", 0.36)

    board.command("sysbus.flash ZeroAll")
    board.command("sysbus.flashctl Trial true")
    board.load(trial)
    board.command("machine Reset")
    own = board.picture("04-trial-after-specter", 1.6)

    board.command("sysbus.flash ZeroAll")
    board.command("sysbus.flashctl Trial false")
    board.load(official)
    board.command("machine Reset")
    returned = board.picture("05-specter-return", 4.1)
    logs = board.execute(allowed_error="Command decoding failed on byte: 0x35")
    require(hashlib.sha256(protection.read_bytes()).hexdigest() ==
            "84d6b2c70a556950196e79847fd4653f819f3c04e17be5f1f33e6fe432a06009",
            "Stock read-protection page differed")
    for path in (first, touched, returned):
        picture = Picture(path)
        require((picture.width, picture.height) == (480, 800), "Stock portrait page missing")
    before, pressed, after = (Picture(path).pixels for path in (first, touched, returned))
    region = lambda pixels, y, count: pixels[y * 480 * 3:(y + count) * 480 * 3]
    pin_header = "2198349621000f1a0710edd5ca977f5da7c271a40021bf435c4e8cba16b0e717"
    require(hashlib.sha256(region(before, 0, 84)).hexdigest() == pin_header and
            region(before, 0, 84) == region(after, 0, 84), "Stock PIN page title changed after reflashing")
    require(region(before, 104, 98) != region(pressed, 104, 98), "Stock PIN input did not react to touch")
    verify_title(own, "Discovery trial")
    reads = re.search(r"CARD READ BLOCKS\s+(0x[0-9a-fA-F]+|[0-9]+)", logs)
    require(reads and int(reads[1], 0) > 0, "Stock firmware did not read card blocks")
    card_files(card, "absent")


def vendor_scanner(directory):
    """Specter on the newer glass, through the choice of a PIN to the settings it gives the scanner."""
    board = Board(directory, "nt35510", trial=False)
    board.command("emulation SetSeed 7")
    board.card()
    board.command("logLevel 2 sysbus.flashctl")
    board.load(Path(os.environ["DISCO_OFFICIAL"]).resolve())
    protection = board.picture("01-specter-protection", 5)
    board.command("machine Reset")
    pin = board.picture("02-specter-pin", 4.1)
    # The digits are shuffled, by the seed above. Position (0, 0) of the first page is (1, 3) of the second.
    # With another digit the two would differ, and Specter would not go on to its scanner.
    first, again, forward = (81, 280), (240, 640), (240, 740)
    for x, y in [*[first] * 4, forward, *[again] * 4, forward]:
        board.command(f"sysbus.i2c1.touch MovePortrait {x} {y}")
        board.command("sysbus.i2c1.touch Press")
        board.run_for()
        board.command("sysbus.i2c1.touch Release")
        last = board.picture("03-specter-done", 0.35)
    board.run_for(2.5)
    board.command("sysbus.usart6 Settings")
    logs = board.execute(allowed_error="Command decoding failed on byte: 0x35")
    for path in (protection, pin, last):
        picture = Picture(path)
        require((picture.width, picture.height) == (480, 800), "Stock portrait page missing")
    require("00=D1 05=01 06=00 0D=00 13=85 2C=01 3F=01 armed=False baud=115200 saves=1" in logs,
            "Specter did not leave the scanner with the settings of our driver")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("panel")
    parser.add_argument("image", type=Path)
    parser.add_argument("mode")
    args = parser.parse_args()
    try:
        if args.mode == "vendor":
            vendor_round_trip(args.directory.resolve(), args.image.resolve())
        elif args.mode == "vendor-scanner":
            vendor_scanner(args.directory.resolve())
        else:
            journey(args.directory.resolve(), args.panel, args.image.resolve(), args.mode)
    except Failure as error:
        parser.exit(1, f"{args.mode}/{args.panel}: {error}\n")
    print(f"{args.mode}/{args.panel}: passed")


if __name__ == "__main__":
    main()
