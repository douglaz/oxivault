#!/usr/bin/env python3
"""signer.py PANEL IMAGE TOOLS FOLDER MODE: the signer on the simulated board. Every journey touches what it
finds in the panel's pixels. TOOLS has the command-line signer, whose texts and files the board must equal, and
the folder `files` from ../../simulator/examples/files.rs."""
import argparse
import itertools
import os
from pathlib import Path
import random
import re
import subprocess
import traceback

from device import Device, FINGERPRINT, PASSPHRASE, WORDS, card_files, command_line, make_card
from journey import CARD_SIZE, Failure, Picture, SENTINEL, require, verify_title
from reader import BIG
from wallet import PART, STANDARD, Secrets, SharedList, code_secrets, join, keys, paper, read_code, split

# From the test vectors of BIP-39.
LONG = ("letter advice cage absurd amount doctor acoustic avoid letter advice cage absurd amount doctor acoustic avoid "
        "letter advice cage absurd amount doctor acoustic bless").split()
EVERYTHING = "".join(map(chr, range(ord(" "), ord("~") + 1)))
OTHERS = {"KEEP.TXT": b"Another file of the card.\n"}


class Run:
    """What a journey is started with."""

    def __init__(self, folder, panel, image, tools):
        self.folder, self.panel, self.image = folder, panel, image
        self.tool, self.files, self.devices = tools / "oxivault-signer", tools / "files", []
        folder.mkdir(parents=True, exist_ok=True)

    def file(self, name):
        return (self.files / f"{name}.psbt").read_bytes()

    def device(self, files=None, **options):
        card = None if files is None else {**OTHERS, **files}
        self.devices.append(Device(self.folder, self.panel, self.image, card, **options))
        return self.devices[-1]

    def descriptor(self, account, *options):
        lines = " ".join(WORDS) + "\n" + PASSPHRASE + "\n"
        done = subprocess.run([self.tool, "descriptor", *options, account], input=lines, capture_output=True, text=True,
                              check=True)
        return done.stdout.strip()

    def expected(self, content):
        """The pages and the signed file."""
        file = self.folder / "expected.psbt"
        file.write_bytes(content)
        text, signed, why = command_line(self.tool, file)
        pages = [part.split("\n") for part in text.strip().split("\n\n")]
        pages = [[re.sub(r"^Page \d+ of \d+: ", "", part[0]), *(row.strip() for row in part[1:])] for part in pages]
        return pages, signed, why


def same_pages(seen, expected):
    """The panel shows the core's texts in their order, and besides them only what belongs to the page."""
    require(len(seen) == len(expected), f"{len(seen)} pages, not {len(expected)}")
    for number, (page, text) in enumerate(zip(seen, expected), 1):
        last = number == len(seen)
        around = [["Sign"] * last, [f"Page {number} of {len(seen)}"], ["Back"] * (number > 1), ["Cancel"],
                  ["Next"] * (not last)]
        require(page == [row for row in text if row] + sum(around, []), f"Page {number}: {page}, not {text}")


def sign(device):
    """From the first page of a review to the choice of the way out."""
    seen = device.read_through()
    device.tap("Sign", "Save to the card")
    return seen


def save(device):
    """The name of the new file. Then the choice again."""
    device.tap("Save to the card", "Saved")
    name = "".join(device.page.text[1:-1])
    device.tap("Go on", "Save to the card")
    return name


def show(device, name, moves=True):
    """All codes, read by somebody else from the pictures of the panel."""
    texts = {}

    def still():
        """Which code it is. One half of a picture may be from the code before, so two of them must be equal. The
        panel shows five in a second."""
        while True:
            before = device.page.rows
            device.run_for(0.22)
            if device.look().rows == before:
                return next(t for t in device.page.text if re.fullmatch(r"Part \d+ of \d+", t))

    def take():
        part = still()
        if part not in texts:
            picture = device.keep(f"{name}-{part.split()[1]}")
            texts[part] = read_code(picture)
        return part

    device.tap("Show as QR codes", "Done")
    count = int(still().split()[-1])
    if count == 1:
        take()
    elif moves:
        # As a phone would see them: they come by themselves, and everyone is there for half a second.
        for _ in range(count * 4):
            take()
        require(len(texts) == count, f"{len(texts)} of {count} codes came by")
        device.tap("Hold")
        part = take()
        # Not only once: codes that still move come around to this one again.
        for _ in range(6):
            device.run_for(0.3)
            device.look()
            require(take() == part, "The code did not stay")
    else:
        device.tap("Hold")
    for _ in range(count if count > 1 else 0):
        before = take()
        device.tap("Next")
        require(take() != before, "Next shows the same code")
    device.tap("Done", "Save to the card")
    require(len(texts) == count, f"{len(texts)} of {count} codes")
    return join(list(texts.values()))


def scan(device, texts, milliseconds=250):
    """Another screen shows these codes over and over."""
    path = device.directory / "codes.txt"
    path.write_text("\n".join(texts) + "\n")
    device.tap("Sign from QR codes", "Scan the QR codes")
    device.command(f"sysbus.usart6 Show @{path} {milliseconds}")


def message_vector():
    lines = (Path(__file__).resolve().parents[2] / "compare/data/message.txt").read_text().splitlines()
    return bytes.fromhex(lines[0]), bytes.fromhex(lines[1])


MESSAGE = [
    ["Sign a message", "No payment.", "This proves control", "of one address.",
     "Box = space", r"\n = line end", r"\\ = one backslash"],
    ["Message address", "tb1q gasx frw8 u5cj", "3gk7 dm4s fk06 c25x", "c2k9 plgv jy", "m/84h/1h/0h/1/4"],
    ["Message text", "Hello␣Worl", "d"], ["Sign this message?", "No payment."]]


def message(run):
    proof, expected = message_vector()
    device = run.device({"proof.psbt": proof})
    device.unlock()
    for n in range(len(MESSAGE)):
        device.open("proof.psbt")
        for _ in range(n):
            device.tap("Next")
        device.tap("Cancel", "Refused")
        device.tap("Go on", "Sign a file")
    device.open("proof.psbt")
    same_pages(sign(device), MESSAGE)
    name = save(device)
    device.close()
    require(device.files() == {**OTHERS, "proof.psbt": proof, name: expected}, "Wrong message files")
    device = run.device()
    device.unlock()
    scan(device, split(proof, "2", 200))
    device.until("Page 1 of 4")
    device.command("sysbus.usart6 Hide")
    same_pages(sign(device), MESSAGE)
    require(show(device, "message") == expected, "Wrong proof QR")


def card(run):
    """B1: from the words to the signed file on the card."""
    pages, signed, _ = run.expected(PAYMENT)
    device = run.device({"payment.psbt": PAYMENT})
    device.unlock()
    device.keep("wallet")
    device.open("payment.psbt")
    same_pages(sign(device), pages)
    require(save(device) == "payment-signed.psbt", "Another name")
    device.close()
    require(device.files() == {**OTHERS, "payment.psbt": PAYMENT, "payment-signed.psbt": signed}, "The card differs")
    device = run.device({})
    device.unlock()
    device.tap("Show the account", "Address type")
    device.tap("Taproot (tb1p)", "Account for watching")
    device.tap("Go on", "Save to the card")
    name = save(device)
    device.tap("Show as QR codes", "Done")
    text = read_code(device.keep("taproot-account"))
    device.close()
    require(text == run.descriptor("0", "--taproot"), "Wrong Taproot QR code")
    require(name == f"tr-{FINGERPRINT}-0.txt" and device.files()[name] == text.encode(),
            "Wrong Taproot account on the card")


def codes(run):
    """B1 and B4: the same with QR codes, both ways, in a mixed order and with repeats, without a card."""
    dice = random.Random(1)
    device = run.device()
    device.unlock()
    for name, encoding, letters in [("payment", "2", 200), ("three", "H", 200), ("twelve", "Z", 300)]:
        content = run.file(name)
        pages, signed, _ = run.expected(content)
        texts = split(content, encoding, letters)
        texts += dice.choices(texts, k=2)
        dice.shuffle(texts)
        scan(device, texts)
        device.until(f"Page 1 of {len(pages)}", limit=60)
        device.command("sysbus.usart6 Hide")
        same_pages(sign(device), pages)
        require(show(device, name) == signed, f"{name}: another file")
        device.tap("Done", "Sign a file")
        print(f"{name}: {len(content)} bytes in {len(texts)} codes, {len(signed)} bytes back")
    # The account goes out the same way, as one code with plain text.
    device.tap("Show the account", "Address type")
    device.tap("SegWit (tb1q)", "Account for watching")
    device.keep("account")
    device.tap("Go on", "Save to the card")
    device.tap("Show as QR codes", "Done")
    text = read_code(device.keep("account-code"))
    require(text == run.descriptor("0"), f"Another account: {text}")
    device.close()


def large_codes(run):
    """B4: a file almost as large as the signer takes, in dense codes at the highest speed, and a larger one."""
    content = run.file("time-5-2-1000")
    pages, signed, _ = run.expected(content)
    device = run.device({})
    device.unlock()
    texts = split(content, "H", 3800)
    scan(device, texts, 700)
    device.command(f'emulation RunFor "{len(texts) * 0.7 * 0.8:.1f}"')
    waited = device.until(f"Page 1 of {len(pages)}", limit=90)
    same_pages(sign(device), pages)
    save(device)
    device.tap("Done", "Sign a file")
    device.command("sysbus.usart6 Hide")
    print(f"{len(content)} bytes in {len(texts)} codes")
    scan(device, split(bytes(300_000), "H", 3800)[:2], 700)
    device.until("Refused")
    require("too large" in device.said("Refused"), f"{device.page.text}")
    device.close()
    require(device.files() == {**OTHERS, "scanned-signed.psbt": signed}, "The card differs")


SILENT = "It does not answer. Switch the device off and on, or use a card."


def scanners(run):
    """B4: scanners that are missing, or in a state that somebody else has left, and texts that are spoiled."""
    device = run.device({"payment.psbt": PAYMENT})
    device.unlock()
    parts = split(PAYMENT, "2", 200)
    # The scanner itself leaves out a code that it has read a moment ago.
    fresh = itertools.cycle(parts)
    reads = f"1 of {len(parts)}"

    def begin(prepare):
        device.command(prepare)
        device.tap("Sign from QR codes")
        device.finish()

    def stop():
        device.tap("Stop", "Sign a file")

    for baud in (0, 38_400):
        begin(f"sysbus.usart6 SetBaud {baud}")
        require(device.said("The scanner") == SILENT, f"{device.page.text}")
        device.keep("no-scanner")
        device.tap("Go on", "Sign a file")
    for prepare in ('State "factory"', 'State "specter"', "SetBaud 57600"):
        begin(f"sysbus.usart6 {prepare}")
        device.run_for(4)
        device.command(f'sysbus.usart6 SendText "{next(fresh)}"')
        device.until(reads)
        device.keep("reads")
        stop()
    begin("version")
    part = next(fresh)
    device.command(f'sysbus.usart6 SendText "{part}"')
    device.until(reads)
    spoiled = {"garbled": "SendGarbage", "slower than any scanner": f'SendText "{part[:4]}" 700',
               "too long": f'SendText "{"A" * 4297}"'}
    for what, bad in spoiled.items():
        device.run_for(5.5)
        device.command(f"sysbus.usart6 {bad}")
        device.until("That was not readable")
        require(reads in device.page.text, f"{what}: a part got lost")
        device.run_for(3.5)
        device.command(f'sysbus.usart6 SendText "{part}"')
        device.until("Hold the QR codes in")
    device.run_for(5.5)
    device.command(f'sysbus.usart6 SendText "{next(fresh)}" 5')
    device.until(f"2 of {len(parts)}")
    other = split(run.file("three"), "2", 200)
    for text, says in [(other[0], "belongs to another file"), ("https://example.org", "is not a part of a file")]:
        device.run_for(0.5)
        device.command(f'sysbus.usart6 SendText "{text}"')
        device.until("Refused")
        require(says in device.said("Refused"), f"{device.page.text}")
        device.tap("Go on", "Sign a file")
        begin("version")
    stop()
    # The card does everything all the same.
    device.command("sysbus.usart6 SetBaud 0")
    device.open("payment.psbt")
    sign(device)
    save(device)
    device.close()
    require("payment-signed.psbt" in device.files(), "No signed file")


def scanner_silent(run, action):
    """The scanner loses its connection after sending the first part."""
    device = run.device()
    device.unlock()
    parts = split(PAYMENT, "2", 200)
    reads = f"1 of {len(parts)}"

    def lose_scanner(part):
        device.tap("Sign from QR codes", "Scan the QR codes")
        device.finish()
        device.command(f'sysbus.usart6 SendText "{part}"')
        device.run_for(0.04)  # The code has arrived, but the 100 ms pause has not ended.
        device.command("sysbus.usart6 SetBaud 0")

    lose_scanner(parts[0])
    device.run_for(0.18)  # The request for the next code is awaiting an answer.
    # The captured frame can still be in the middle of drawing the progress.
    require(any(row.startswith("Parts rea") for row in device.look().text),
            f"First part missing: {device.page.text}")
    if action == "stop":
        device.down(*device.page.find("Stop").middle)
        device.run_for(0.05)
        device.up()
        device.until("Sign a file", limit=2)
        device.command("sysbus.usart6 SetBaud 115200")
        lose_scanner(parts[1])
        device.until("The scanner", limit=2)
        require(device.said("The scanner") == SILENT, f"{device.page.text}")
        device.tap("Go on", "Sign a file")
        device.command("sysbus.usart6 SetBaud 115200")
        device.tap("Sign from QR codes", "Scan the QR codes")
        device.finish()
        device.command(f'sysbus.usart6 SendText "{parts[2]}"')
        device.until(reads)
        return
    device.run_for(1)
    notice = list(device.look().text)
    device.run_for(292)
    require("Locked" not in device.look().text, "Scanner silence locked the wallet too early")
    waited = device.until("Locked", limit=17, step=1)
    print(f"Locked about {293.22 + waited:.0f} s after the first part was sent")
    require(notice[0] == "The scanner" and " ".join(notice[1:-1]) == SILENT, f"Scanner notice: {notice}")
    search(device, Secrets(WORDS, PASSPHRASE), "after the scanner fell silent")


def texts(run):
    """B3: every kind of page of the core, and long lists of files."""
    names = ["outputs", "no-payment", "everything", "many"]
    files = {f"{name}.psbt": run.file(name) for name in names}
    long = "a-name-that-does-not-fit-into-one-row-of-the-screen-for-sure.psbt"
    files |= {long: PAYMENT, **{f"z {i:02}.psbt": PAYMENT for i in range(65)}}
    device = run.device(files)
    device.unlock()
    warnings = set()
    for name in names:
        pages, _, _ = run.expected(files[f"{name}.psbt"])
        device.tap("Sign a file", "Many files")
        require(device.said("Many files").startswith("The card has more than 64 PSBT files."), "Another text")
        device.tap("Go on", "Which file?")
        device.keep("files")
        while f"{name}.psbt" not in device.page.text:
            device.tap("Down")
        device.tap(f"{name}.psbt", f"Page 1 of {len(pages)}")
        seen = []
        while True:
            seen.append(device.page.text)
            if name != "many" or len(seen) in (1, len(pages)):
                device.keep(f"{name}-{len(seen)}")
            if seen[-1][0].startswith("Warning"):
                warnings.add(seen[-1][0])
                require(device.page.color(4, 4) == (255, 178, 0), "A warning has the colour of other pages")
            if len(seen) == len(pages):
                break
            device.tap("Next")
        same_pages(seen, pages)
        # Back to the first page and away. Nothing is signed.
        for number in range(min(len(pages) - 1, 3)):
            device.tap("Back")
            require(device.page.text == seen[-2 - number], "Back shows another page")
        device.tap("Cancel", "Refused")
        require(device.said("Refused") == "Rejected. Nothing is signed.", f"{device.page.text}")
        device.tap("Go on", "Sign a file")
        print(f"{name}: {len(pages)} pages")
    require(warnings == {"Warning: high fee", "Warning: not change", "Warning: no payment"}, f"{warnings}")
    device.tap("Sign a file", "Many files")
    device.tap("Go on", "Which file?")
    listed = []
    while True:
        listed += [t for t in device.page.text if t.endswith(".psbt") or t.endswith("-")]
        before = device.page.text
        device.tap("Down")
        if device.page.text == before:
            break
    require(len(listed) == 64 and listed == sorted(listed), f"{len(listed)} files: {listed}")
    device.close()
    require(device.files() == {**OTHERS, **files}, "The card differs")


REFUSALS = {
    "refusals": "The file is not honest: a previous transaction is not the one that the input names.",
    "refusals-1": "The file ends too early.",
    "refusals-2": "This is not a PSBT file. Files in Base64 have to be decoded first.",
    "no-previous": "The file lacks the previous transaction of an input.",
    "other": "An input is not from this wallet.",
    "too-large": "The file is too large. This signer reads up to 160 KB.",
}


def refusals(run):
    """B5: files that are not signed, and cards that do not work."""
    files = {f"{name}.psbt": run.file(name) for name in REFUSALS}
    device = run.device(files)
    device.unlock()
    for name, why in REFUSALS.items():
        device.open(f"{name}.psbt")
        title = "The card" if name == "too-large" else "Refused"
        require(device.said(title) == why, f"{name}: {device.page.text}")
        device.keep(name)
        device.tap("Go on", "Sign a file")
    require(device.files() == {**OTHERS, **files}, "The card differs")
    device.command("sysbus.sd Remove")
    device.tap("Sign a file", "The card")
    require(device.said("The card") == "There is no card in the slot.", f"{device.page.text}")
    device.tap("Go on", "Sign a file")
    empty = run.folder / "empty.img"
    make_card(empty, OTHERS)
    device.command(f"sysbus.sd Insert @{empty} {CARD_SIZE}")
    device.tap("Sign a file", "No file")
    device.keep("no-file")
    device.tap("Go on", "Sign a file")
    blank = run.folder / "blank.img"
    blank.write_bytes(bytes(CARD_SIZE))
    device.command(f"sysbus.sd Insert @{blank} {CARD_SIZE}")
    device.tap("Sign a file", "The card")
    require("must have FAT format" in device.said("The card"), f"{device.page.text}")
    device.close()


def typing(run):
    """Item 3: 24 words with corrections, and a passphrase with every printable character."""
    device = run.device()
    device.start()
    device.tap("Go on", "Type the words")
    device.keep("start")
    device.tap("Type the words", "Word 1")
    secret = Secrets(WORDS, PASSPHRASE)
    for word in WORDS[:11]:
        device.type_word(word)
    require(search(device, secret, "eleven words typed", ("the words", "the letters")),
            "the search did not find the words")
    device.tap("Cancel", "Forget these words?")
    device.tap("Forget them", "Type the words")
    no_words_seen(device, "after cancelling eleven words")
    search(device, secret, "after cancelling eleven words")
    device.tap("Type the words", "Word 1")
    # Only letters that lead to a word can be touched. No word begins with an x.
    off = lambda letter: device.page.color(*(lambda line: (line.x - 8, line.y))(device.page.find(letter)))
    require(off("x") != off("y"), "An x looks like any other letter")
    before = device.page.text
    device.tap("x")
    require(device.page.text == before, "The x was taken")
    for number, word in enumerate(LONG, 1):
        device.type_word("zoo" if number in (3, 24) else word)
        if number == 5:
            device.keep("word")
    # The first word of the second page, and one of the first.
    device.keep("words")
    device.tap("Words", "Touch a word to correct it")
    device.keep("list")
    for number in (24, 3):
        if number > 12:
            device.tap("Others")
        numbers = [int(t) for t in device.page.text if t.isdigit()]
        shown = [t for t in device.page.text if t.isalpha() and t not in ("Others",)]
        require(sorted(numbers) == list(range(13, 25) if number > 12 else range(1, 13)), f"{numbers}")
        require(len(shown) == 12, f"{shown}")
        device.tap(str(number), f"Word {number}")
        require("zoo" in device.page.text, f"{device.page.text}")
        device.keep("again")
        device.type_word(LONG[number - 1])
    device.tap("Go on", "That was the last")
    device.tap("That was the last", "Passphrase")
    device.type_text(EVERYTHING + "x")
    device.keep("passphrase")
    device.tap("Delete")
    shown = "".join(device.page.text[i] for i in range(1, len(device.page.text)) if device.page.lines[i].y < 230)
    require("95 characters" in device.page.text, f"{device.page.text}")
    require(shown.replace(" ", "") == EVERYTHING.replace(" ", ""), f"{shown}")
    fingerprint = keys(LONG, EVERYTHING, [])[0]
    device.tap("Go on", f"Wallet {fingerprint}")
    # Wrong words are refused, and can be corrected.
    device.tap("Forget the words", "Oxivault signer")
    device.tap("Go on", "Type the words")
    device.tap("Type the words", "Word 1")
    for word in WORDS[:11] + ["zoo"]:
        device.type_word(word)
    device.tap("That was the last", "Passphrase")
    device.tap("Go on", "Refused")
    require(device.said("Refused") == "The words are wrong: their checksum does not fit.", f"{device.page.text}")
    device.tap("Go on", "That was the last")
    device.tap("Delete")
    device.type_word("yellow")
    device.tap("That was the last", "Passphrase")
    device.tap("Go on", f"Wallet {keys(WORDS, '', [])[0]}")
    device.close()


def search(device, secrets, when, allowed=(), flash_before=None):
    """Nothing of these secrets is anywhere, but for the kinds that are allowed inside the chip."""
    inside = ("sram", "ccm")
    memories = {name: device.dump(name) for name in (*inside, "sdram", "flash", "backup")}
    if device.card_image.exists():
        memories["card"] = device.card_image.read_bytes()
    if flash_before is not None:
        require(memories.pop("flash") == flash_before, f"{when}: the flash was changed")
    found = {name: secrets.find(memory) for name, memory in memories.items()}
    found = {name: kinds for name, kinds in found.items() if kinds}
    print(f"{when}: {found or 'nothing secret'}")
    for name, kinds in found.items():
        require(name in inside and set(kinds) <= set(allowed), f"{when}: {kinds} in {name}")
    # Behind the picture and the parts of files nothing was ever written.
    require(not any(memories["sdram"][768_000:0x100000]) and not any(memories["sdram"][0x141000:]),
            f"{when}: something else is in the outer memory")
    return found


def no_words_seen(device, when):
    """None of the words is in the picture, by its pixels and not by what the program says."""
    texts = " ".join(device.look().text)
    require(not [word for word in WORDS if word in texts] and PASSPHRASE not in texts, f"{when}: {texts}")


MASTER = ("a private key", "a chain code")
OPEN = (*MASTER, "a child private key", "a child chain code")


def leave_scan_text(device, secret):
    symbols = subprocess.check_output(
        ["arm-none-eabi-nm", "-S", "--demangle=rust", device.image.with_suffix(".elf")], text=True)
    [(address, length)] = re.findall(
        r"^([0-9a-f]+) ([0-9a-f]+) b oxivault_signer_disco::scanner::BYTES$", symbols, re.M)
    address, length = int(address, 16), int(length, 16)
    device.tap("Sign from QR codes", "Scan the QR codes")
    device.finish()
    # Plant an unread byte at the end of the simulated receiver's queue.
    device.command(f"sysbus WriteByte {address + length - 1:#x} 0xa6")
    parts = split(PAYMENT, "2", 200)
    device.command(f'sysbus.usart6 SendText "{parts[0]}"')
    device.until(f"1 of {len(parts)}")
    text = parts[0][:40].encode()
    require(text in device.dump("sram"), "The search cannot find the scanned text")
    device.tap("Stop", "Sign a file")
    offset = address - 0x20000000
    require(not any(device.dump("sram")[offset:offset + length]), "The scanner queue still holds bytes")
    # Somebody may have shown a code of seed words.
    require(not any(text in device.dump(name) for name in ("sram", "ccm", "sdram")),
            "The scanned text stays after its page")
    secret.add("scanned text", text, False)


def see_words(device, text, row="Scan the words", title="Scan the words"):
    """Chooses this row, and holds a code before the scanner."""
    device.tap(row, title)
    # The scanner leaves out a code that it has read a moment ago.
    device.run_for(5.5)
    device.look()
    device.command(f'sysbus.usart6 SendText "{text}"')


def draw(device, on_last):
    """From the question after new words to the page for the passphrase. Every part of the code goes onto paper, and
    the device reads what ZBar has read there."""
    device.tap("Draw it on paper", "Keep this private")
    device.tap("Go on")
    parts = []
    while "Done" not in device.page.text:
        parts and device.tap("Next")
        parts.append((next(filter(PART.fullmatch, device.page.text)), device.squares()))
    device.keep("last-part")
    on_last(parts)
    device.tap("Done", "Is the drawing right?")
    see_words(device, read_code(paper(parts, device.directory / "paper.pgm")), "Scan the drawing")
    device.until("The drawing is right")
    device.keep("drawing-right")
    device.tap("Go on", "Passphrase")


def ends(device, place, inspect, ways=None):
    """Every end that comes without a touch of the user, or these `ways`, each from the page that is shown now."""
    def quiet():
        device.run_for(290)
        device.until("Locked", limit=15, step=1)

    def reset():
        device.command("machine Reset")
        device.until("Oxivault signer", limit=8)

    def crash():
        device.command("sysbus.cpu PC 0x20000000")
        device.until("Started again", limit=8)

    before, checkpoint = device.page.rows, device.directory / "ends.save"
    device.command(f"Save @{checkpoint}")
    for end, way in (ways or {"five quiet minutes": quiet, "a reset": reset, "a crash": crash}).items():
        way()
        inspect(f"{place}, after {end}")
        device.restore(checkpoint, before)
    checkpoint.unlink()


def words_codes(run):
    """Words from a code, codes where others belong, the check of a backup, and what is left of all that."""
    secret = code_secrets(Secrets(WORDS, PASSPHRASE), WORDS)
    gone = lambda when: search(device, secret, when)
    wallet = f"Wallet {FINGERPRINT}"
    device = run.device()
    device.start()
    device.tap("Go on", "Scan the words")
    see_words(device, split(PAYMENT, "2", 200)[0])
    device.until("Refused")
    device.keep("no-words")
    device.tap("Go on", "Scan the words")
    see_words(device, STANDARD)
    device.until("Keep these private")
    device.keep("private")
    device.tap("Show", "Words 1 to 6")
    require([t for t in device.page.text if t in WORDS] == WORDS[:6], f"{device.page.text}")
    device.keep("scanned-words")
    require(search(device, secret, "with words from a code", ("the words", "the letters")), "the words are not found")
    ends(device, "words from a code", gone)
    device.tap("Cancel", "Scan the words")
    gone("words from a code, after Cancel")
    see_words(device, STANDARD)
    device.until("Keep these private")
    device.tap("Show", "Words 1 to 6")
    device.tap("Next", "Words 7 to 12")
    device.tap("Go on", "Passphrase")
    device.type_text(PASSPHRASE)
    device.tap("Go on", wallet)
    device.keep("wallet")

    # The words are no payment and no list, and the signer does not say what they are.
    see_words(device, STANDARD, "Sign from QR codes", "Scan the QR codes")
    device.until("Refused")
    require(not re.search("[0-9]{4}", device.said("Refused")), f"{device.page.text}")
    device.tap("Go on", "Shared wallets")
    device.tap("Shared wallets", "Open from a QR code")
    see_words(device, STANDARD, "Open from a QR code", "Scan the QR codes")
    device.until("Refused")
    require(not re.search("[0-9]{4}", device.said("Refused")), f"{device.page.text}")
    device.tap("Go on", "Back")
    device.tap("Back", wallet)

    def check(words, passphrase, title):
        device.tap("Check a backup", "Scan the words")
        if words == WORDS:
            see_words(device, STANDARD)
            device.until("Passphrase")
        else:
            device.tap("Type the words", "Word 1")
            for word in words:
                device.type_word(word)
            device.tap("That was the last", "Passphrase")
        device.type_text(passphrase)
        if words == WORDS and passphrase == PASSPHRASE:
            ends(device, "the check of a backup", gone)
        device.tap("Go on", title)
        device.keep("backup")
        other = keys(words, passphrase, [])[0]
        require(f"Open wallet {FINGERPRINT}, backup {other}." in device.said(title), f"{device.page.text}")
        require(search(device, secret, title, MASTER), "the wallet is not open any more")
        device.tap("Go on", wallet)

    check(WORDS, PASSPHRASE, "The backup is right")
    check(WORDS, PASSPHRASE + "x", "Not the same wallet")
    # One word is another one, which does not spoil the checksum.
    check([word.replace("year", "absent") for word in WORDS], PASSPHRASE, "Not the same wallet")
    ends(device, "the wallet after the checks", gone, {
        "Forget the words": lambda: device.tap("Forget the words", "Oxivault signer"),
        "Switch off": lambda: device.tap("Switch off", "Switched off")})
    device.close()


def receiving(run):
    device = run.device()
    device.unlock()
    device.keep("wallet")
    wallet = f"Wallet {FINGERPRINT}"
    tape = " ".join(WORDS) + "\n" + PASSPHRASE + "\n"
    high = 2147483647
    secret = Secrets(WORDS, PASSPHRASE, [f"{purpose}h/1h/1h/0/{i}"
                                        for purpose in (84, 86) for i in (0, 1, high)])

    def type_number(value):
        for digit in str(value):
            device.tap_line(device.only(digit, 328))

    def open_address(kind):
        device.tap("Show an address", "Address type")
        device.tap(kind, "Receiving account")
        type_number(1)
        device.tap("Go on", "Address 0")

    for purpose, kind in [(84, "SegWit (tb1q)"), (86, "Taproot (tb1p)")]:
        options = ["--taproot"] if purpose == 86 else []

        def check(index):
            address = subprocess.run([run.tool, "address", *options, "1", str(index)], input=tape,
                                     capture_output=True, text=True, check=True).stdout.strip()
            rows = [line.text for line in device.page.lines if line.font is BIG and 72 <= line.y < 432]
            # The longest path has a second row after the four address rows.
            require("".join(rows).replace(" ", "") == address + f"m/{purpose}h/1h/1h/0/{index}",
                    f"{device.page.text}, expected {address}")
            return address

        open_address(kind)
        check(0)
        device.down(*device.page.find("Next").middle)
        device.run_for(0.05)
        device.up()
        elapsed = device.until("Address 1", limit=0.5, step=0.025)
        print(f"{kind}: next address in at most {elapsed * 1000:.0f} ms")
        check(1)
        device.tap("Previous", "Address 0")
        check(0)
        device.tap("Index", "Address number")
        type_number(high + 1)
        device.tap("Go on")
        require("Number is too large" in device.page.text, device.page.text)
        device.tap("Cancel", "Address 0")
        device.tap("Index", "Address number")
        type_number(high)
        device.tap("Go on", f"Address {high}")
        expected = check(high)
        device.keep(f"receive-{purpose}")
        device.tap("QR code", "Back")
        qr = device.keep(f"receive-{purpose}-qr")
        require(read_code(qr) == expected, "QR for another address")
        rows = [line.text for line in device.page.lines if line.font is BIG and 396 <= line.y < 655]
        require("".join(rows).replace(" ", "") == expected, f"QR text: {rows}")
        device.tap("Back", f"Address {high}")
        check(high)
        device.tap("Wallet", wallet)
        require(search(device, secret, f"after leaving {kind}", OPEN), "missing master key")
        print(f"receiving stack: {device.stack_used()} bytes")
    open_address("Taproot (tb1p)")
    device.command("machine Reset")
    # The memory keeps what it had, or the search after the start would show nothing.
    require(search(device, secret, "after a reset while receiving, before the start", OPEN),
            "the reset has emptied the memory")
    device.until("Oxivault signer", limit=8)
    search(device, secret, "after a reset while receiving")
    device.close()


def secrets(run):
    """B6: what is left of the secrets, and where, until when."""
    secret = Secrets(WORDS, PASSPHRASE)
    device = run.device({"payment.psbt": PAYMENT, "tap.psbt": run.file("tap-1")})
    device.start()
    first = device.page.rows
    search(device, secret, "at the first page")
    device.tap("Go on", "Type the words")
    device.tap("Type the words", "Word 1")
    for word in WORDS:
        device.type_word(word)
    found = search(device, secret, "with all words typed", ["the words", "the letters"])
    require(found, "The search does not find the words where they are")
    device.tap("That was the last", "Passphrase")
    no_words_seen(device, "at the passphrase")
    device.type_text(PASSPHRASE)
    device.tap("Go on", f"Wallet {FINGERPRINT}")

    def is_open(when):
        no_words_seen(device, when)
        require(search(device, secret, when, MASTER), f"{when}: the search does not find the keys")

    is_open("with a wallet")
    device.open("payment.psbt")
    is_open("after the SegWit review")
    # What the core reads is inside the chip, and nowhere else.
    require(PAYMENT in device.dump("sram") and PAYMENT not in device.dump("sdram"), "The file is in the outer memory")
    sign(device)
    is_open("after signing")
    save(device)
    device.tap("Done", "Sign a file")
    is_open("after saving")
    device.tap("Show the account", "Address type")
    device.tap("SegWit (tb1q)", "Account for watching")
    device.tap("Go on", "Save to the card")
    device.tap("Show as QR codes", "Done")
    key = run.descriptor("0").split("]")[1].split("/")[0].encode()
    require(key in device.dump("sdram"), "The search does not find the text of the account")
    device.tap("Done", "Save to the card")
    device.tap("Done", "Sign a file")
    require(not any(key in device.dump(region) for region in ("sram", "ccm", "sdram")),
            "The text of the account stays after its page")
    device.open("tap.psbt")
    is_open("after the Taproot review")
    sign(device)
    is_open("after signing with a tweaked key")
    save(device)
    device.tap("Done", "Sign a file")
    is_open("after saving the Taproot payment")
    payment = run.file("tap-1")
    require(payment in device.dump("sram"), "The search does not find the payment before Forget")
    leave_scan_text(device, secret)
    device.tap("Forget the words", "Oxivault signer")
    require(device.page.rows == first, "The first page has other pixels than before")
    search(device, secret, "after Forget the words")
    require(not any(payment in device.dump(region) for region in ("sram", "ccm", "sdram")),
            "After Forget the words: the payment")

    unlock_again(device)
    leave_scan_text(device, secret)
    device.tap("Switch off", "Switched off")
    device.keep("off")
    require(device.page.text == ["Switched off", "Everything is", "forgotten. Now you", "can pull the cable."],
            f"{device.page.text}")
    search(device, secret, "after Switch off")
    left = sum(byte != 0 for byte in device.dump("sram"))
    print(f"{left} bytes of variables are not 0, and {device.stack_used()} of the stack are used")
    # It stays there, and no touch brings it back.
    off = device.page.rows
    for y in (100, 300, 760):
        device.down(240, y)
        device.run_for(0.1)
        device.up()
        device.run_for(4)
    require(device.look().rows == off, "It does not stay off")
    require("reset triggered" not in device.log, "The watchdog came")
    device.close()


def unlock_again(device):
    """From the first page."""
    device.tap("Go on", "Type the words")
    device.tap("Type the words", "Word 1")
    for word in WORDS:
        device.type_word(word)
    device.tap("That was the last", "Passphrase")
    device.type_text(PASSPHRASE)
    device.tap("Go on", f"Wallet {FINGERPRINT}")


def dice_setup(run, length, exits=False):
    """Numbered words, exact confirmation, and every way out of dice setup."""
    from hashlib import sha256
    import sys

    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "scripts"))
    from dice_reference import ROLLS, sentence

    minimum = 50 if length == 12 else 99
    rolls = ROLLS[:minimum]
    digest = sha256(rolls).digest()
    entropy = digest[:length * 4 // 3]
    words = sentence(entropy)
    other_entropy = bytearray(entropy)
    other_entropy[2] ^= 1
    wrong = sentence(other_entropy)
    wrong_at = next(i for i, (a, b) in enumerate(zip(words, wrong), 1) if a != b)
    assert wrong_at > 1
    wallet = f"Wallet {keys(words, PASSPHRASE, [])[0]}"
    repeated = (b"345612" * 17)[:minimum]
    secret = code_secrets(Secrets(words, PASSPHRASE), words)
    secret.add("dice throws", rolls, False)
    secret.add("repeated dice throws", repeated, False)
    secret.add("dice digest", digest)
    secret.add("dice checksum", sha256(entropy).digest())
    secret.add("words with the wrong word", " ".join(wrong).encode(), False)
    packed = b"".join(word.encode().rjust(8, b"\0")[::-1] for word in words)
    for i in range(0, len(packed) - 8, 8):
        secret.parts[packed[i:i + 16]] = "packed dice words"

    device = run.device({})
    device.start()
    device.tap("Go on", "New words from dice")
    device.keep("start-menu")
    flash_before = device.dump("flash")
    checkpoint = device.directory / "dice.save"

    def inspect(when, allowed=()):
        return search(device, secret, when, allowed, flash_before)

    def stop(place):
        device.keep(place)
        if not exits:
            return
        before = device.page.rows
        device.command(f"Save @{checkpoint}")

        if place == "type-again":
            device.tap("Cancel", "Forget these words?")
            device.tap("Forget them", "New words from dice")
        elif place == "throws":
            # One touch too many costs nothing.
            device.tap("Cancel", "Forget the throws?")
            device.tap("Go on throwing", f"Throws: {minimum}")
            device.tap("Cancel", "Forget the throws?")
            device.tap("Forget them", "New words from dice")
        else:
            if place == "code":
                device.tap("Cancel", "Draw them as a code?")
                device.tap("Go on", "Passphrase")
            device.tap("Go on" if place == "bad-dice" else "Cancel", "New words from dice")
        inspect(f"after cancelling {place}")
        device.restore(checkpoint, before)
        device.command("machine Reset")
        device.until("Oxivault signer", limit=8)
        inspect(f"after cutting power at {place}")
        device.restore(checkpoint, before)
        if place == "backup-1":
            device.command("sysbus.cpu PC 0x20000000")
            device.until("Started again", limit=8)
            inspect("after a crash with the words on the panel")
            device.restore(checkpoint, before)
        checkpoint.unlink()

    def picture_probe(kind, from_column, to_column):
        raw = device.dump("sdram")
        # The framebuffer stores portrait columns as landscape rows, from right to left.
        pitch = 800 * 2
        strip = raw[(480 - to_column) * pitch:(480 - from_column) * pitch]
        require(any(strip), f"no pixels for {kind}")
        secret.parts[strip] = kind

    def enter(digits):
        positions = {digit: device.only(digit, 380).middle for digit in "123456"}
        for digit in digits.decode():
            device.down(*positions[digit])
            device.run_for(0.055)
            device.up()
            device.run_for(0.16)
        device.settle()

    def backup(first_copy):
        for first in range(1, length + 1, 6):
            title = f"Words {first} to {first + 5}"
            require(device.page.text[0] == title, f"expected {title}: {device.page.text}")
            numbered = [f"{first + i} {word}" for i, word in enumerate(words[first - 1:first + 5])]
            actual = [" ".join(line.text for line in row)
                      for y, row in itertools.groupby(device.page.lines, key=lambda line: line.y)
                      if 60 <= y < 700]
            require(actual == numbered, f"wrong numbered words: {actual}")
            if first_copy:
                picture_probe("picture of dice words", 70, 132)
                stop(f"backup-{first}")
            button = "Type" if first + 5 == length else "Next"
            upcoming = "Word 1" if button == "Type" else f"Words {first + 6} to {first + 11}"
            device.tap(button, upcoming)

    try:
        device.tap("New words from dice", "How many words?")
        stop("length")
        device.tap(f"{length} words", "Throw the dice")
        if exits:
            enter(repeated)
            device.tap("Make", "Bad dice")
            stop("bad-dice")
            device.tap("Go on", "New words from dice")
            device.tap("New words from dice", "How many words?")
            device.tap(f"{length} words", "Throw the dice")
        wrong_digit = b"1" if rolls.endswith(b"6") else b"6"
        enter(rolls[:-1] + wrong_digit)
        device.tap("Delete", f"Throws: {minimum - 1}")
        enter(rolls[-1:])
        require(f"Throws: {minimum}" in device.page.text and rolls[-8:].decode() in device.page.text,
                f"bad throw count or order: {device.page.text}")
        picture_probe("picture of throws", 8, 186)
        stop("throws")
        device.down(*device.page.find("Make").middle)
        device.run_for(0.05)
        device.up()
        waited = device.until("Keep these private", limit=8, step=0.05)
        print(f"{length} words from {minimum} throws in {waited:.2f} s")
        stop("privacy")
        device.tap("Show", "Words 1 to 6")
        backup(True)
        entered = 2 if exits else 0
        for word in wrong[:entered]:
            device.type_word(word)
        stop("type-again")
        for word in wrong[entered:]:
            device.type_word(word)
        title = f"Word {wrong_at} is wrong"
        device.tap("That was the last", title)
        stop("wrong-word")
        device.tap("See the words again", "Words 1 to 6")
        backup(False)
        for word in words:
            device.type_word(word)
        device.tap("That was the last", "Draw them as a code?")

        def on_last(parts):
            code_secrets(secret, words, parts)
            picture_probe("picture of the code", 8, 470)
            stop("code")
            if exits:
                ends(device, "the last part of the code", inspect)

        draw(device, on_last)
        stop("passphrase")
        device.type_text(PASSPHRASE)
        device.tap("Go on", wallet)

        device.keep("wallet")
        require(inspect("with a dice wallet", OPEN), "no master key was found")
        require(device.files() == OTHERS, "dice setup wrote to the card")
        used = device.stack_used()
        print(f"{length} words: {used} bytes of stack")
        require(used < 64 * 1024, "too much stack")
        if exits:
            before = device.page.rows
            device.command(f"Save @{checkpoint}")
        device.tap("Forget the words", "Oxivault signer")
        inspect("after Forget the words")
        if exits:
            device.restore(checkpoint, before)
            device.tap("Switch off", "Switched off")
            inspect("after Switch off")
    finally:
        checkpoint.unlink(missing_ok=True)
    device.close()


def quiet(run):
    """B6: five minutes without a touch, on the wallet's page."""
    secret = Secrets(WORDS, PASSPHRASE)
    device = run.device()
    device.unlock()
    leave_scan_text(device, secret)
    # A touch counts from the start again, wherever it is. Something that lies on the glass does not.
    # The title is no button.
    device.run_for(290)
    title = device.look().lines[0].middle
    device.down(*title)
    device.run_for(0.1)
    device.up()
    device.run_for(20)
    require(device.look().text[0] == f"Wallet {FINGERPRINT}", f"It did not feel the touch: {device.page.text}")
    device.down(*title)
    device.run_for(279)
    require(device.look().text[0] == f"Wallet {FINGERPRINT}", f"Too early: {device.page.text}")
    device.until("Locked", limit=25, step=1)
    device.up()
    device.settle()
    require(device.said("Locked").startswith("Nobody touched the screen for five minutes"), f"{device.page.text}")
    no_words_seen(device, "locked")
    search(device, secret, "after five minutes")
    device.keep("locked")
    device.tap("Go on", "Oxivault signer")
    device.close()


def quiet_words(run):
    """B6: the same with the words on the display."""
    device = run.device()
    device.start()
    device.tap("Go on", "Type the words")
    device.tap("Type the words", "Word 1")
    for word in WORDS[:5]:
        device.type_word(word)
    device.tap("Words", "Touch a word to correct it")
    device.run_for(299)
    device.until("Locked", limit=5)
    no_words_seen(device, "locked with words")
    search(device, Secrets(WORDS, PASSPHRASE), "after five minutes with the words")
    device.close()


def mistakes(run):
    """B6: the program crashes or hangs, with the words on the display and with an open wallet."""
    secret = Secrets(WORDS, PASSPHRASE)
    device = run.device({"payment.psbt": PAYMENT})
    marks = {"sdram": 0xC0F0_0000, "sram": 0x2004_FF00, "ccm": 0x1000_0100}
    # `wfi` and a jump back to it: the program waits for something that never comes.
    forever = run.image.read_bytes().index(b"\x30\xbf\xfd\xe7")
    device.start()
    for place, end in [("words", "crash"), ("wallet", "hang"), ("words", "hang"), ("wallet", "crash")]:
        if place == "words":
            device.tap("Go on", "Type the words")
            device.tap("Type the words", "Word 1")
            for word in WORDS[:5]:
                device.type_word(word)
            device.tap("Words", "Touch a word to correct it")
        else:
            unlock_again(device)
        for address in marks.values():
            device.command(f"sysbus WriteDoubleWord {address} 0x5EC2E700")
        at = 0x0800_0000 + forever if end == "hang" else 0x2000_0000
        device.command(f"sysbus.cpu PC {at}")
        resets = device.log.count("Watchdog reset triggered!")
        waited = device.until("Started again", limit=8, step=0.2)
        require(device.log.count("Watchdog reset triggered!") - resets == (end == "hang"), "Another kind of reset")
        no_words_seen(device, "after that")
        for name, address in marks.items():
            require(device.value(f"sysbus ReadDoubleWord {address}") == 0, f"The start leaves the {name} as it was")
        search(device, secret, f"after a {end} with the {place}, {waited:.1f} s later")
        device.keep(f"{place}-{end}")
        require(device.said("Started again") == "The signer stopped by a mistake. It has forgotten the words.",
                f"{device.page.text}")
        device.tap("Go on", "Oxivault signer")
    device.close()


def fingers(run):
    """B8: touches that are none. No one of them signs, skips a page or types twice."""
    files = {"payment.psbt": PAYMENT, "twelve.psbt": run.file("twelve")}
    device = run.device(files)
    device.start()
    device.tap("Go on", "Type the words")
    device.tap("Type the words", "Word 1")
    # A finger that is on the glass for a moment only.
    line = device.page.find("s")
    typed = 0
    for i in range(12):
        device.down(*line.middle)
        device.run_for(0.001 + i / 1000)
        device.up()
        device.settle()
        if "sad" in device.page.text:
            typed += 1
            require("s" == device.page.text[1], f"{device.page.text[:4]}")
            device.tap("Delete")
    print(f"{typed} of 12 touches between 1 and 12 ms were felt, each once")
    # Two letters, one after the other without a break between the fingers.
    device.down(*line.middle)
    device.run_for(0.05)
    device.move_to(*device.page.find("a").middle)
    device.run_for(0.05)
    device.up()
    device.settle()
    require("sad" not in device.page.text and "abandon" not in device.page.text, "A finger that slid has typed")
    for word in WORDS:
        device.type_word(word)
    device.tap("That was the last", "Passphrase")
    # The contact of a light finger is lost for a moment. This page stays from one letter to the next.
    middle = device.only("o", 270).middle
    for i in range(8):
        for pause in (0.015, 0.1):
            device.down(*middle)
            device.run_for(0.04 + 0.003 * i)
            device.up()
            device.run_for(pause)
    device.settle()
    require("8 characters" in device.page.text, f"A light finger: {device.page.text[:4]}")
    for _ in range(8):
        device.tap("Delete")
    device.type_text(PASSPHRASE)
    device.tap("Go on", f"Wallet {FINGERPRINT}")

    # A finger goes down where the file will be while the program still looks for it, and stays there.
    device.tap("Sign a file", "Which file?")
    place = device.page.find("payment.psbt").middle
    device.tap("Cancel", "Sign a file")
    device.down(*device.page.find("Sign a file").middle)
    device.run_for(0.05)
    device.up()
    device.run_for(0.045)
    device.down(*place)
    device.until("Which file?")
    device.up()
    device.settle()
    require("Which file?" in device.page.text, "A finger from the page before has chosen a file")
    device.tap("payment.psbt", "Page 1 of 4")

    def nothing(what, act):
        before = device.page.rows
        act()
        device.up()
        device.settle()
        require(device.page.rows == before, f"{what}: {device.page.text}")
        print(f"nothing happens: {what}")

    def path(*places):
        for place in places:
            device.move_to(*place) if place is not places[0] else device.down(*place)
            device.run_for(0.06)

    def two(place):
        device.command("sysbus.i2c1.touch Second true")
        device.down(*place)
        device.run_for(0.1)
        device.up()
        device.command("sysbus.i2c1.touch Second false")

    def second_joins(place):
        device.down(*place)
        device.run_for(0.05)
        device.command("sysbus.i2c1.touch Second true")
        device.run_for(0.05)
        device.command("sysbus.i2c1.touch Second false")
        device.run_for(0.05)

    following, beside = device.page.find("Next").middle, (240, 560)
    cancel = device.page.find("Cancel").middle
    nothing("two fingers", lambda: two(following))
    nothing("a second finger comes and goes", lambda: second_joins(following))
    nothing("a finger slides off", lambda: path(following, beside))
    nothing("a finger slides onto the button", lambda: path(beside, following))
    nothing("a finger slides from one button to another", lambda: path(cancel, following))
    # Off and back again is a touch of this button, as everywhere.
    path(following, beside, following)
    device.up()
    device.settle()
    require("Page 2 of 4" in device.page.text, f"{device.page.text}")
    # The finger is lifted, and goes down again at once and stays: one page, not two.
    device.down(*following)
    device.run_for(0.05)
    device.up()
    device.run_for(0.04)
    device.down(*following)
    device.run_for(2)
    device.up()
    device.settle()
    require(any(f"Page {n} of 4" in device.page.text for n in (3, 4)), f"{device.page.text}")
    while "Page 4 of 4" not in device.page.text:
        device.tap("Next")
    device.keep("sign")
    # Whoever goes on touching the place of *Next* does not sign.
    for _ in range(5):
        nothing("Next once more on the last page", lambda: path(following))
    green = device.page.find("Sign").middle
    nothing("two fingers on Sign", lambda: two(green))
    nothing("a finger slides onto Sign", lambda: path(following, green))
    nothing("a finger slides off Sign", lambda: path(green, beside[:1] + (300,)))
    device.tap("Sign", None)
    device.finish()
    # Touches all the time while the program works, where the next page has its buttons.
    row = device.page.find("Save to the card").middle
    device.tap("Done", "Sign a file")
    device.open("twelve.psbt")
    device.read_through()
    device.down(*green)
    device.run_for(0.05)
    device.up()
    for _ in range(8):
        device.run_for(0.04)
        device.down(*row)
        device.run_for(0.04)
        device.up()
    device.run_for(0.2)
    require("Signing." in device.look().text, "The work was over too early for this")
    device.finish()
    require("Save to the card" in device.page.text, f"A touch during the work counted: {device.page.text}")
    print("nothing happens: 8 touches while the program signs")
    device.close()
    require(device.files() == {**OTHERS, **files}, "The card differs")


OLD = {"a much longer name than eight letters.txt": bytes([0x5A]) * 70_000,
       "OLD.BIN": bytes(i * 7 % 256 for i in range(3000))}


def cut_points(device):
    """In words of 4 bytes: at the first one, in the middle of a block, behind some of the content, and at each
    of the last eight blocks, one of them in its middle. The first try is in peace, to learn how many there are."""
    before = device.value("sysbus.sd WordsWritten")
    save(device)
    blocks = (device.value("sysbus.sd WordsWritten") - before) // 128
    early = blocks - 8
    points = [1, 64, *(n * 128 for n in range(1, early, -(-early // 4))), early * 128 + 60,
              *(n * 128 for n in range(early, blocks + 1))]
    print(f"{blocks} blocks for the new file, {len(points)} points")
    return points


def whole_or_not(card, files, signed, point):
    """Whether the new file is there. Everything else is as before."""
    now = card_files(card)
    new = now.pop("twelve-signed.psbt", None)
    require(now == files, f"point {point}: another file has changed")
    require(new in (None, signed), f"point {point}: half a signed file")
    return new is not None


def pulled(run):
    """B7: the card is pulled out while the signed file is written."""
    content = run.file("twelve")
    signed = run.expected(content)[1]
    files = {**OTHERS, **OLD, "twelve.psbt": content}
    device = run.device({**OLD, "twelve.psbt": content})
    device.unlock()
    device.open("twelve.psbt")
    sign(device)
    card, seen = run.folder / "pulled.img", {True: 0, False: 0}
    for point in cut_points(device):
        make_card(card, files)
        device.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")
        device.command(f"sysbus.sd CutAfterWords {point} false")
        device.tap("Save to the card")
        device.finish()
        title = device.page.text[0]
        device.command("sysbus.sd Remove")
        there = whole_or_not(card, files, signed, point)
        seen[there] += 1
        require(title in ("The card", "Saved") and (there or title != "Saved"), f"point {point}: {device.page.text}")
        print(f"after {point / 128:.1f} blocks: {title}, the new file is {'whole' if there else 'not there'}")
        # The same card is good for another try.
        device.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")
        device.tap("Go on", "Save to the card")
        name = save(device)
        device.command("sysbus.sd Remove")
        now = card_files(card)
        require(name == ("twelve-signed-2.psbt" if there else "twelve-signed.psbt") and now[name] == signed,
                f"point {point}: the second time")
    require(all(seen.values()), f"All points on one side: {seen}")


def power(run, part):
    """B7: the power fails while the signed file is written."""
    content = run.file("twelve")
    signed = run.expected(content)[1]
    files = {**OTHERS, **OLD, "twelve.psbt": content}
    device = run.device({**OLD, "twelve.psbt": content})
    device.start()
    card, points = run.folder / "power.img", None
    while points is None or points:
        unlock_again(device)
        device.open("twelve.psbt")
        sign(device)
        if points is None:
            points = cut_points(device)[int(part)::3]
        point = points.pop()
        make_card(card, files)
        device.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")
        device.command(f"sysbus.sd CutAfterWords {point} true")
        device.tap("Save to the card")
        if "Saved" in device.page.text:
            device.command("machine Reset")
        device.until("Oxivault signer", limit=8)
        device.command("sysbus.sd Remove")
        there = whole_or_not(card, files, signed, point)
        print(f"after {point / 128:.1f} blocks: the new file is {'whole' if there else 'not there'}")
        device.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")


def hundred(run):
    """B9: 100 payments one after the other, without a new start. The stack does not grow."""
    device = run.device()
    device.unlock()
    stack = [device.stack_used()]
    for first in range(0, 100, 5):
        files = {f"{i:02}.psbt": run.file(f"hundred-{i:02}") for i in range(first, first + 5)}
        card = run.folder / f"card-{first:02}.img"
        make_card(card, files)
        device.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")
        for name in files:
            device.open(name)
            sign(device)
            save(device)
            device.tap("Done", "Sign a file")
        device.command("sysbus.sd Remove")
        signed = {name.replace(".", "-signed."): run.expected(content)[1] for name, content in files.items()}
        require(card_files(card) == {**files, **signed}, f"The files from {first} on differ")
        stack.append(device.stack_used())
    print(f"100 payments, stack used after each five: {stack}")
    # A word that every payment leaves would make 200 bytes in the second half. Less may come from an interrupt
    # at the deepest place, which is a matter of luck.
    require(stack[-1] - stack[10] < 200 and 3 * stack[-1] <= 2 * 65_536, "The stack grows, or is too small")


def payments(run, folder):
    """B2: files from somewhere else, for ../../scripts/payments.py. The name says the way there and back."""
    device = run.device({})
    device.unlock()
    for path in sorted(Path(folder).glob("*.psbt")):
        name, content = path.stem, path.read_bytes()
        put, take = name.split("-")
        out = run.folder / name
        out.mkdir()
        card = out / "card.img"
        make_card(card, {f"{name}.psbt": content})
        device.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")
        pages = run.expected(content)[0]
        if put.startswith("card"):
            device.open(f"{name}.psbt")
        else:
            scan(device, split(content, "Z", 300))
            device.until(f"Page 1 of {len(pages)}")
            device.command("sysbus.usart6 Hide")
        same_pages(sign(device), pages)
        if take == "card":
            saved = save(device)
            device.command("sysbus.sd Remove")
            (out / saved).write_bytes(card_files(card)[saved])
        else:
            show(device, name, moves=False)
            for picture in run.folder.glob(f"*-{name}-*.png"):
                picture.rename(out / f"{picture.stem}-code.png")
        device.tap("Done", "Sign a file")


    for path in sorted((Path(folder) / "bad").glob("*.psbt")):
        content = path.read_bytes()
        card = run.folder / "bad.img"
        device.command("sysbus.sd Remove")
        make_card(card, {"bad.psbt": content})
        device.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")
        device.open("bad.psbt")
        if path.stem == "signed":
            device.read_through()
            device.tap("Sign", "Refused")
        why = device.said("Refused")
        require(why and card_files(card) == {"bad.psbt": content}, f"{path.stem}: changed the card")
        print(f"{path.stem}: {why}")
        device.tap("Go on", "Sign a file")


def series_timing(device):
    """How long each of the first four complete codes is visible after a long signature."""
    device.down(*device.page.find("Show as QR codes").middle)
    device.run_for(0.05)
    device.up()
    # The model samples the panel at five frames a second. Read the QR square in its framebuffer
    # to time the parts more closely, and use the QR reader to recognize complete parts.
    raw, picture = (device.directory / name for name in ("series.rgb565", "series.pgm"))
    frame, since, changed, part, spans = b"", 0, 0, None, []
    for ms in range(70, 6000, 20):
        device.run_for(0.02)
        device.command(f"sysbus.sdram DumpBinary @{raw} 0 768000")
        pixels = raw.read_bytes()[::2]
        square = b"".join(pixels[i + 56:i + 536] for i in range(0, 800 * 480, 800))
        if square != frame:
            if part == len(spans) + 1:
                spans.append((since - changed, ms - since))
                changed = ms
            frame, since, part = square, ms, None
        elif ms - since == 40:
            picture.write_bytes(b"P5\n480 480\n255\n" + square)
            try:
                code = read_code(picture)
            except AssertionError:
                continue
            if code.startswith("B$") and int(code[4:6], 36) > 12:
                part = int(code[6:8], 36) + 1
                if part == 5 and len(spans) == 4:
                    break
    print(f"Version 23 QR first four parts (until whole, still), ms: {spans}")
    require(len(spans) == 4 and min(still for _, still in spans) >= 350, "A large QR part did not stay")
    device.look()
    device.tap("Hold", "Move")
    device.tap("Done", "Save to the card")


def times(run, name):
    """How long somebody waits, in instructions of the core and in the time of an instruction for each cycle."""
    content = run.file(name) if name != "keys" else PAYMENT
    device = run.device({"a.psbt": content})
    device.command("sysbus.iwdg Hungry 0")

    def measure(what, label, page):
        x, y = device.page.find(label).middle
        device.down(x, y)
        device.run_for(0.05)
        device.up()
        device.run_for(0.02)
        before = device.value("sysbus.cpu ExecutedInstructions")
        while page not in " ".join(device.look().text):
            device.run_for(0.05)
        count = device.value("sysbus.cpu ExecutedInstructions") - before
        device.finish()
        print(f"time {what}: {count / 1e6:.0f} million instructions")

    if name == "keys":
        device.start()
        device.tap("Go on", "Type the words")
        device.tap("Type the words", "Word 1")
        for word in WORDS:
            device.type_word(word)
        device.tap("That was the last", "Passphrase")
        device.type_text(PASSPHRASE)
        measure("making the keys", "Go on", f"Wallet {FINGERPRINT}")
    else:
        device.unlock()
        device.tap("Sign a file", "Which file?")
        measure(f"reading and checking {name}, {len(content)} bytes", "a.psbt", "Page 1 of")
        device.read_through()
        measure(f"signing {name}", "Sign", "Save to the card")
        if name == "time-64-2-0":
            series_timing(device)
        measure(f"saving {name}", "Save to the card", "Saved")
    hungry = device.value("sysbus.iwdg Hungry")
    print(f"{name}: no food for the watchdog for {hungry} ms, stack used {device.stack_used()}")
    # The watchdog waits at least 2.7 s, and with slow memory the real chip may need three times as long.
    require(hungry < 900, "too near to a new start")


DOCS = Path(__file__).resolve().parents[2] / "docs"


def hands_on(run):
    """The steps of ../../docs/first-specter.md, one after the other, on a board that has Specter. The pictures
    there must be the ones that come here."""
    payment = (DOCS / "first-device/payment.psbt").read_bytes()
    device = run.device({"KEEP.TXT": SENTINEL, "payment.psbt": payment}, trial=False)
    pictures = run.folder / "pictures"
    pictures.mkdir()
    # Specter asks for a chip that this board has not, and goes on without it.
    device.allowed.append("Command decoding failed on byte: 0x35")

    def copy(image, ours):
        """What the drive of the programmer does with a file."""
        device.command("sysbus.flash ZeroAll")
        for model, rule in (("flashctl", "Trial"), ("dsi", "Strict")):
            device.command(f"sysbus.{model} {rule} {str(ours).lower()}")
        device.load(image)
        device.command("machine Reset")

    def specter(seconds):
        device.run_for(seconds)
        return Picture(device.picture("specter")).pixels[:84 * 480 * 3]

    def trial(name, title, *texts, wait=0.0):
        """A page of the trial, which is as wide as the board lies."""
        path = device.picture(name, wait)
        page = verify_title(path, title)
        for text, y in texts:
            page.text(text, y=y, scale=1)
        subprocess.run(["magick", path, pictures / f"{name}.png"], check=True)

    def signer(name):
        device.keep(name).rename(pictures / f"{name}.png")

    # Specter writes to the flash, and the model tells about each word.
    device.command("logLevel 3 sysbus.flashctl")
    official = Path(os.environ["DISCO_OFFICIAL"]).resolve()
    copy(official, False)
    specter(5)
    device.command("machine Reset")
    before = specter(4.1)

    copy(run.image.with_name("trial.bin"), True)
    trial("trial", "Discovery trial", (run.panel.upper(), 180), wait=1.6)
    device.touch()
    trial("colors", "Display")
    device.touch()
    device.move(0, 0)
    device.command("sysbus.i2c1.touch Press")
    for x, y in [(0, 0), (799, 0), (799, 479), (0, 479), (385, 264)]:
        device.move(x, y)
        device.run_for()
    trial("touch", "Touch")
    device.command("sysbus.i2c1.touch Release")
    device.run_for()
    device.touch()
    trial("card", "Card files", ("KEEP.TXT", 158))
    device.touch()
    device.touch()
    trial("written", "QR scanner", ("Card: trial.txt saved and read back", 194), wait=0.8)
    device.touch(200)
    device.run_for(0.8)
    device.command('sysbus.usart6 SendText "DISCOVERY TRIAL"')
    trial("scanner", "QR scanner", ("DISCOVERY TRIAL", 238), wait=0.46)
    device.touch()
    trial("random", "Random generator", ("Generator passed", 194))
    device.touch()
    device.touch()
    trial("watchdog", "Discovery trial", ("Reset by watchdog", 264), wait=4.8)
    device.touch()
    device.touch()
    device.touch()
    device.touch(200)
    device.touch()
    device.touch()
    device.touch(200)
    device.touch()
    trial("crash", "Discovery trial", ("Reset after crash", 264), wait=1.5)

    copy(official, False)
    require(specter(4.1) == before, "Specter does not come back after the trial")

    copy(run.image, True)
    device.start()
    signer("signer")
    unlock_again(device)
    signer("wallet")
    device.open("payment.psbt")
    signer("payment")
    device.read_through()
    signer("sign")
    device.tap("Sign", "Save to the card")
    device.tap("Save to the card", "Saved")
    signer("saved")
    device.tap("Go on", "Save to the card")
    device.tap("Done", "Sign a file")
    device.tap("Switch off", "Switched off")
    signer("off")

    copy(official, False)
    require(specter(4.1) == before, "Specter does not come back after the signer")
    device.close()
    files = device.files()
    signed = (DOCS / "first-device/payment-signed.psbt").read_bytes()
    require(files["payment-signed.psbt"] == signed and files["KEEP.TXT"] == SENTINEL, "The card differs")
    text = (DOCS / "first-specter.md").read_text()
    for new in sorted(pictures.iterdir()):
        require(f"(first-specter/{new.name})" in text, f"The instructions do not show {new.name}")
        old = DOCS / "first-specter" / new.name
        pixels = [subprocess.run(["magick", path, "ppm:-"], check=True, capture_output=True).stdout
                  for path in (old, new)]
        require(pixels[0] == pixels[1], f"{old} is not what the board shows")


def shared_wallets(run):
    """One registered wallet on the board, with both payment transports and memory checks."""
    fixtures = Path(os.environ["SHARED_JOURNEY_FILES"])
    body = (fixtures / "list.wallet").read_bytes()
    unanimous = (fixtures / "all-required.wallet").read_bytes()
    device = run.device({"list.wallet": (fixtures / "sparrow.wallet").read_bytes(), "required.wallet": unanimous,
                         "payment.psbt": (fixtures / "first.psbt").read_bytes(),
                         "wrong-key.wallet": (fixtures / "wrong-key.wallet").read_bytes()})
    device.command("sysbus.iwdg Hungry 0")
    device.unlock()
    device.open("payment.psbt")
    require("Shared wallets" in device.said("Refused"), "the refusal does not say which wallet to open")
    device.keep("shared-payment-without-wallet")
    device.tap("Go on", f"Wallet {FINGERPRINT}")
    device.tap("Shared wallets", "Open from the card")
    device.keep("shared-wallets")

    def choose(name, wait):
        device.tap("Open from the card", "Which file?")
        while name not in device.page.text:
            device.tap("Down")
        device.tap(name, wait)

    listed = SharedList(body, (fixtures / "address.txt").read_text())
    secret = Secrets(WORDS, PASSPHRASE)
    # Signing derives both branches, whichever the payment uses.
    for path, label in (("48h/1h/0h/2h/0/0", "shared"), ("48h/1h/0h/2h/1/0", "shared"),
                        ("2147483647h", "approval")):
        for scalar, chain in keys(WORDS, PASSPHRASE, (path,))[2][1:]:
            secret.add(f"a {label} private key", scalar)
            secret.add(f"a {label} chain code", chain)

    def list_wiped(device, when):
        for region in ("sram", "ccm", "sdram"):
            found = listed.find(device.dump(region))
            require(not found, f"{when}: the list stays in {region}: {found}")

    for page in range(12):
        choose("required.wallet", "3 of 3")
        for _ in range(page):
            device.tap("Next")
        if page == 10:
            device.keep("all-signers-required")
        device.tap("Cancel", "Open from the card")

    choose("wrong-key.wallet", "Refused")
    device.keep("wrong-signer-key")
    device.tap("Go on", "Open from the card")

    code = device.directory / "descriptor-qr.txt"
    code.write_bytes(body + b"\n")
    device.tap("Open from a QR code", "Scan the QR codes")
    device.keep("scan-wallet")
    device.command(f"sysbus.usart6 Show @{code} 250")
    device.until("2 of 3")
    device.command("sysbus.usart6 Hide")
    device.keep("scanned-wallet")
    device.tap("Cancel", "Open from the card")

    device.tap("Export this key", "Shared wallet account")
    device.keep("coordinator-account")
    device.tap("Go on", "Save to the card")
    device.keep("coordinator-export")
    key = b"[" + body.split(b"[", 1)[1].split(b"/<0;1>/*", 1)[0]
    exported = save(device)
    require(device.files()[exported] == key, "wrong coordinator key on the card")
    device.tap("Show as QR codes", "Done")
    require(read_code(device.keep("coordinator-key")).encode() == key, "wrong coordinator key in the QR code")
    device.tap("Done", "Show as QR codes")
    device.tap("Done", "Open from the card")
    list_wiped(device, "after exporting the coordinator key")
    search(device, secret, "after exporting the coordinator key", MASTER)

    choose("list.wallet", "2 of 3")
    # The search itself on trial.
    require(any(listed.find(device.dump(region)) for region in ("sram", "ccm")), "the open list is not found")
    for page in range(10):
        device.keep(f"list-{page:02}")
        device.tap("Next")
    device.keep("approve-list")
    device.tap("Approve", "Save the approval")
    device.keep("shared-wallet")
    device.tap("Save the approval", "Approval name")
    device.type_text("Test wallet")
    device.keep("approval-name")
    device.command("sysbus.sd CutAfterWords 1 false")
    device.tap("Go on", "The card")
    device.keep("approval-card-pulled")
    device.command("sysbus.sd Remove")
    require(not any(name.endswith(".approval") for name in device.files()), "a cut approval stayed on the card")
    device.command(f"sysbus.sd Insert @{device.card_image} {CARD_SIZE}")
    device.tap("Go on", "Save the approval")
    device.tap("Save the approval", "Approval name")
    device.type_text("Test wallet")
    device.tap("Go on", "Saved")
    device.keep("approval-saved")
    saved_name = "".join(device.page.text[1:-1])
    saved = device.files()[saved_name]
    device.tap("Go on", "Save the approval")
    device.tap("Close shared wallet", "Open from the card")
    list_wiped(device, "after saving the approval and closing")
    search(device, secret, "after saving the approval and closing", MASTER)

    card = run.folder / "shared-payment.img"

    def replace_card(files):
        device.command("sysbus.sd Remove")
        make_card(card, files)
        device.command(f"sysbus.sd Insert @{card} {CARD_SIZE}")
        device.card_image = card

    code_at = 8 + saved[7]
    renamed = saved[:8] + bytes([saved[8] ^ 1]) + saved[9:]
    altered = saved[:code_at + 64] + (fixtures / "changed.wallet").read_bytes()
    for label, data, outcome in (("name", renamed, "Approval code is wrong"),
                                 ("list", altered, "Approval code is wrong"),
                                 ("cut", saved[:code_at], "Refused")):
        replace_card({"saved.approval": data})
        choose("saved.approval", outcome)
        device.keep(f"approval-{label}")
        if label == "list":
            device.tap("Review the full list", "2 of 3")
        device.tap("Go on" if label == "cut" else "Cancel", "Open from the card")
        list_wiped(device, f"approval with a wrong {label}")

    replace_card({"saved.approval": saved})
    choose("saved.approval", "Saved approval")
    device.tap("Cancel", "Open from the card")
    for from_card in (True, False):
        for name in ("first", "last"):
            raw = (fixtures / f"{name}.psbt").read_bytes()
            signed = (fixtures / f"{name}.signed").read_bytes()
            replace_card({"saved.approval": saved, "payment.psbt": raw})
            choose("saved.approval", "Saved approval")
            device.keep("approval-confirmation")
            device.tap("Open", "Save the approval")
            device.tap("Show an address", "Address 0")
            address = "".join(line.replace(" ", "") for line in device.page.text[1:5])
            require(address == (fixtures / "address.txt").read_text(), f"another address: {address}")
            device.keep("shared-address")
            device.tap("Wallet", "Save the approval")
            started = device.value("sysbus.cpu ExecutedInstructions")
            if from_card:
                device.open("payment.psbt")
            else:
                scan(device, split(raw, "2", 200))
                device.until("This device adds", limit=60)
                device.command("sysbus.usart6 Hide")
            device.keep("shared-payment")
            sign(device)
            instructions = device.value("sysbus.cpu ExecutedInstructions") - started
            if from_card:
                saved_payment = save(device)
                require(card_files(card)[saved_payment] == signed, f"{name}: the card has another file")
            else:
                require(show(device, f"shared-{name}") == signed, f"{name}: the codes give another file")
            print(f"{name} by {'card' if from_card else 'QR'}: {instructions / 1e6:.0f} million instructions, "
                  f"{device.stack_used()} bytes of stack")
            device.tap("Done", "Save the approval")
            device.tap("Close shared wallet", "Open from the card")
            list_wiped(device, "Close shared wallet")
            search(device, secret, "after closing the shared wallet", MASTER)

    hungry = device.value("sysbus.iwdg Hungry")
    print(f"shared wallet: no food for the watchdog for {hungry} ms")
    require(hungry < 900, "too near to a new start")
    replace_card({"saved.approval": saved})
    choose("saved.approval", "Saved approval")
    device.tap("Open", "Save the approval")
    device.tap("Forget the words", "Oxivault signer")
    search(device, secret, "after forgetting the words with a shared wallet open")
    list_wiped(device, "Forget the words")
    device.close()

    for exit in ("Locked", "Switch off"):
        device = Device(run.folder / exit.lower().replace(" ", "-"), run.panel, run.image, {"saved.approval": saved})
        run.devices.append(device)
        device.unlock()
        device.tap("Shared wallets", "Open from the card")
        choose("saved.approval", "Saved approval")
        device.tap("Open", "Save the approval")
        if exit == "Locked":
            device.until("Locked", limit=310, step=5)
        else:
            device.tap("Switch off", "Switched off")
        device.keep("shared-wallet-exit")
        search(device, secret, exit)
        list_wiped(device, exit)
        device.close()

    other = Device(run.folder / "other-passphrase", run.panel, run.image, {"saved.approval": saved})
    run.devices.append(other)
    device = other
    other.unlock(passphrase="other", fingerprint=keys(WORDS, "other", ())[0])
    other.tap("Shared wallets", "Open from the card")
    choose("saved.approval", "Approval code is wrong")
    other.keep("another-passphrase")
    other.close()


JOURNEYS = {"message": message, "card": card, "codes": codes, "large-codes": large_codes, "scanners": scanners, "texts": texts,
            "receiving": receiving,
            "refusals": refusals, "typing": typing, "secrets": secrets, "quiet": quiet, "mistakes": mistakes,
            "dice-12": lambda run: dice_setup(run, 12),
            "dice-24": lambda run: dice_setup(run, 24), "dice-exits": lambda run: dice_setup(run, 24, True),
            "quiet-words": quiet_words, "words-codes": words_codes, "fingers": fingers, "pulled": pulled, "hundred": hundred, "hands-on": hands_on,
            "shared": shared_wallets}
# These have a word behind their name.
WITH = {"power": power, "payments": payments, "times": times, "scanner": scanner_silent}


def main():
    global PAYMENT
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("panel")
    parser.add_argument("image", type=Path)
    parser.add_argument("tools", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("mode")
    args = parser.parse_args()
    run = Run(args.folder.resolve(), args.panel, args.image.resolve(), args.tools.resolve())
    PAYMENT = run.file("payment")
    name, _, rest = args.mode.partition("-")
    try:
        WITH[name](run, rest) if name in WITH else JOURNEYS[args.mode](run)
        for device in run.devices:
            device.close()
    except (Failure, AssertionError):
        traceback.print_exc()
        parser.exit(1, f"{args.mode}/{args.panel}: FAILED\n")
    finally:
        for device in run.devices:
            device.close(check=False)
    print(f"{args.mode}/{args.panel}: passed")


if __name__ == "__main__":
    main()
