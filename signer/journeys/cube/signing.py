#!/usr/bin/env python3
"""signing.py WHERE TOOLS FOLDER JOURNEY...: the signer on the Maix Cube. WHERE is the simulator, or the image of
the signer for the emulated board. Every journey reads the pages from the dots of the display, and presses the
three buttons. TOOLS is the same as for ../disco/signer.py."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
sys.path[1:1] = [str(HERE.parent / "disco"), str(HERE.parents[1] / "scripts")]
from board import Cube  # noqa: E402
import chip  # noqa: E402
from device import FINGERPRINT, PASSPHRASE, WORDS  # noqa: E402
from dice_reference import ROLLS, sentence  # noqa: E402
from hands import Desk  # noqa: E402
import signer  # noqa: E402
from signer import OTHERS, require  # noqa: E402
from wallet import INDICES, STANDARD, join, keys, read_code, split  # noqa: E402

PICTURES = json.loads((HERE / "pages.json").read_text())
SIGN, APPROVE = "Sign this transaction?", "Approve shared wallet"


class Run(signer.Run):
    """What a journey is started with. `expected` and the rest are those of the other board."""

    def __init__(self, folder, where, tools):
        super().__init__(folder, None, where, tools)
        self.pages, self.kept, self.emulated = {}, 0, where.suffix == ".bin"

    def device(self, files=None, **options):
        folder = self.folder / f"device-{len(self.devices) + 1}"
        files = None if files is None else {**OTHERS, **files}
        device = Cube(folder, self.image, files, **options) if self.emulated else Desk(self.image, folder / "card", files)
        device.pictures = self.tool.with_name("pictures")
        self.devices.append(device)
        return device

    def keep(self, device, name):
        """The page is as it was when somebody looked at it."""
        page = device.page
        self.kept += 1
        self.pages[name] = [str(page), hashlib.sha256(b"".join(page.dots)).hexdigest()]
        colors = [bytes(color) for color in ((0, 0, 0), (255, 255, 255), (255, 176, 0), (176, 176, 176))]
        picture = self.folder / f"{self.kept:03}-{name}.ppm"
        picture.write_bytes(b"P6\n240 240\n255\n" + b"".join(colors[dot] for row in page.dots for dot in row))
        (self.folder / "pages.json").write_text(json.dumps(self.pages, indent=1) + "\n")
        return picture

    def check_pages(self, group=None):
        """The pages of this journey, or some of those that belong to a group of journeys."""
        known = PICTURES.get(group or self.folder.name, {})
        for name, page in self.pages.items():
            require(known.get(name) == page, f"{name} has changed: {page[0]}")
        require(group or known.keys() == self.pages.keys(), f"These did not come: {known.keys() - self.pages.keys()}")
        print(f"{len(self.pages)} pages, each as it was when somebody looked at it")


def through(run, device, name):
    """The pages of a review, and back from the last one to the page before."""
    for number in itertools.count(1):
        run.keep(device, f"{name}-{number}")
        if device.page.place:
            break
        device.press("enter")
    device.take("Back to the pages")
    require(str(device.page) == run.pages[f"{name}-{number - 1}"][0], f"Another page: {device.page}")
    while not device.page.note.startswith("Page 1 "):
        device.press("previous")
    device.press("previous")


def new_words(run):
    """Words from dice. The throws are far from chance, then good."""
    device = run.device()
    take, press, keep = device.take, device.press, lambda name: run.keep(device, name)
    keep("first")
    press("enter")
    keep("start")
    device.take("New words from dice", "How many words?")
    keep("how-many")
    take("12 words", "Throw the dice")
    keep("throws")
    for digit in "123456" * 9:
        take(digit)
    keep("throws-enough")
    take("Leave", "Forget the throws?")
    keep("forget-throws")
    press("enter")
    take("Make", "Bad dice")
    keep("bad-dice")
    press("enter")
    device.take("New words from dice", "How many words?")
    take("12 words", "Throw the dice")
    for digit in ROLLS[:50].decode():
        take(digit)
    take("Make", "Keep these private")
    keep("private")
    new = sentence(hashlib.sha256(ROLLS[:50]).digest()[:16])
    for first in (1, 7):
        press("enter")
        keep(f"words-{first}")
        require([row.split() for row in device.page.rows] ==
                [[str(first + i), word] for i, word in enumerate(new[first - 1:first + 5])], f"{device.page}")
    press("next", 5)
    require(device.page.title == "Words 7 to 12", "The words were gone too early")
    press("previous", 3)
    keep("leave-new-words")
    press("enter")
    press("enter", 2)
    for word in ["zoo", *new[1:]]:
        device.type_word(word)
    take("These are all words", "Word 1 is wrong")
    keep("wrong-word")
    take("Type them again", "Word 1")
    for word in new:
        device.type_word(word)
    take("These are all words", "Draw them as a code?")
    keep("draw")
    require(not any(word in str(device.page) for word in new), f"The words are still there: {device.page}")
    drawing = device.draw(run.folder / "drawing.pgm")
    keep("drawn")
    require(read_code(drawing) == numbers(new), "The drawing has other words")
    # Another drawing is wrong, and the code comes again.
    take("Scan the drawing", "Scan the words")
    device.see([STANDARD])
    keep("wrong-drawing")
    press("enter")
    take("See the code again")
    keep("keep-private")
    press("enter")
    press("next", 2)
    press("previous")
    device.expect("Hide this: A2, 2 of 25")
    press("enter")
    keep("leave-drawing")
    press("enter")
    device.expect("Hide this: A2, 2 of 25")
    press("enter")
    take("Leave", "Is the drawing right?")
    take("Scan the drawing", "Scan the words")
    device.see_paper(drawing)
    keep("right-drawing")
    press("enter")
    device.expect("Passphrase: 0")
    device.type_text("")
    device.expect(f"Wallet {keys(new, '', [])[0]}")
    run.check_pages()


def numbers(words):
    """The digits of their code."""
    listed = (HERE.parents[1] / "core/src/tests/english.txt").read_text().split()
    return "".join(f"{listed.index(word):04}" for word in words)


def words_codes(run):
    """Words from both kinds of codes, codes where others belong, and the check of a backup."""
    device = run.device()
    take, press, keep = device.take, device.press, lambda name: run.keep(device, name)
    payment = split(run.file("payment"), "2", 200)[0]
    bits = "".join(f"{i:011b}" for i in INDICES)[:128]
    compact = int(bits, 2).to_bytes(16, "big")

    def scan(text, row="Scan the words", title="Scan the words"):
        take(row, title)
        device.see([text])

    press("enter")
    scan(payment)
    keep("no-words")
    press("enter")
    for text in (STANDARD, compact):
        take("Scan the words", "Scan the words")
        keep("scan") if text == compact else None
        device.see([text])
        device.expect("Keep these private")
        keep("private")
        for first in (1, 7):
            press("enter")
            require([row.split() for row in device.page.rows] ==
                    [[str(first + i), word] for i, word in enumerate(WORDS[first - 1:first + 5])], f"{device.page}")
        press("enter")
        device.type_text(PASSPHRASE)
        device.expect(f"Wallet {FINGERPRINT}")
        if text == STANDARD:
            take("Forget the words")
            take("Forget them")
            press("enter")
    # The words are no payment and no list, and the signer does not say what they are.
    device.scan([STANDARD])
    keep("no-payment")
    press("enter")
    take("Shared wallets")
    scan(STANDARD, "Open from a QR code", "Scan the QR codes")
    keep("no-list")
    press("enter")
    take("Back")
    check_backup(run, device)
    run.check_pages()


def check_backup(run, device):
    """With a wallet open: the same words, one word that is wrong, and another passphrase."""
    take = device.take

    def check(words, passphrase, title, name):
        take("Check a backup", "Check a backup")
        if words is None:
            take("Scan the words", "Scan the words")
            device.see([STANDARD])
            device.expect("Passphrase: 0")
        else:
            device.type_words(words)
        device.type_text(passphrase)
        device.expect(title)
        other = keys(words or WORDS, passphrase, [])[0]
        require(f"Open wallet {FINGERPRINT}, backup {other}." in device.page.text, f"{device.page}")
        run.keep(device, name)
        device.press("enter")
        device.expect(f"Wallet {FINGERPRINT}")

    check(None, PASSPHRASE, "The backup is right", "backup-right")
    check(WORDS, PASSPHRASE, "The backup is right", "backup-typed")
    check(None, PASSPHRASE + "2", "Not the same wallet", "backup-passphrase")
    # These words have a good checksum too.
    check(["abandon"] * 11 + ["about"], PASSPHRASE, "Not the same wallet", "backup-words")
    # The checksum finds most wrong words.
    take("Check a backup")
    device.type_words(WORDS[:-1] + ["zoo"])
    device.type_text("")
    device.expect("Refused")
    device.press("enter")
    take("Leave")
    take("Discard it", f"Wallet {FINGERPRINT}")


def typing(run):
    """Words that are typed, with mistakes, and a passphrase with every letter."""
    device = run.device()
    take, press, keep = device.take, device.press, lambda name: run.keep(device, name)
    press("enter")
    take("Type the words", "Word 1")
    keep("word-1")
    take("s")
    keep("second-letter")
    take("a")
    take("d")
    keep("whole-words")
    for label in ("Delete", "Delete letter", "Delete letter"):
        take(label)
    for word in WORDS[:11]:
        device.type_word(word)
    keep("word-12")
    take("Leave", "Discard this entry?")
    keep("discard")
    press("enter")
    device.type_word("zoo")
    keep("all-words")
    take("These are all words", "Passphrase: 0")
    keep("passphrase")
    take("Go on")
    keep("no-passphrase")
    press("enter")
    keep("wrong-checksum")
    press("enter")
    take("Delete word", "Word 12")
    device.type_word("yellow")
    take("These are all words")
    everything = "".join(map(chr, range(ord(" "), ord("~") + 1)))
    for group in ("Small letters", "Capital letters", "Digits and signs"):
        take(group)
        keep(group.lower().replace(" ", "-"))
        take("Other letters")
    device.type_text(everything)
    device.expect(f"Wallet {keys(WORDS, everything, [])[0]}")
    take("Forget the words", "Forget the words?")
    keep("forget")
    press("enter")
    take("Forget the words")
    take("Forget them", "Oxivault signer")
    run.check_pages()


def message(run):
    """A message by card, left from every page and then signed, and the same one by QR codes."""
    proof, expected = signer.message_vector()

    def read():
        actual = [[title, *filter(None, rows)] for title, rows in device.read_through()]
        require(actual == signer.MESSAGE, f"Message pages: {actual}")
        device.approve("Message signed")

    device = run.device({"proof.psbt": proof})
    device.unlock()
    for n in range(len(signer.MESSAGE)):
        device.open("proof.psbt")
        for _ in range(n):
            device.press("enter")
        if device.page.place:
            device.take("Leave, do not sign", "Refused")
        else:
            device.press("previous", n + 1)
            device.take("Leave", "Refused")
        device.press("enter")
    device.open("proof.psbt")
    read()
    device.take("Save to the card", "Saved")
    device.press("enter")
    device.take("Done")
    device.scan(split(proof, "2", 200))
    read()
    texts = device.codes(lambda page: run.keep(device, page))
    require(join(texts) == expected, "Another message file by codes")
    require(device.files() == {**OTHERS, "proof.psbt": proof, "message-signed.psbt": expected},
            "Wrong message files")


def files(run):
    """Payments, with every kind of warning."""
    names = ("payment", "outputs", "no-payment", "everything", "refusals")
    device = run.device({**{f"{name}.psbt": run.file(name) for name in names},
                         "a-name-that-does-not-fit-into-one-row.psbt": run.file("payment")})
    take, press, keep = device.take, device.press, lambda name: run.keep(device, name)
    device.unlock()
    keep("wallet")
    take("Sign a file", "Which file?")
    keep("files")
    press("next", 9)
    keep("files-end")
    press("previous", 9)
    press("enter")
    for name in ("outputs", "no-payment", "everything"):
        device.open(f"{name}.psbt")
        through(run, device, name)
        keep("leave-payment")
        take("Leave", "Refused")
        keep("rejected")
        press("enter")
    device.open("refusals.psbt")
    keep("not-honest")
    press("enter")
    device.open("payment.psbt")
    device.read_through()
    take("Sign the payment")
    keep("sign-now")
    take("Not yet", SIGN)
    device.approve("Signed")
    keep("signed")
    take("Save to the card", "Saved")
    keep("saved")
    press("enter")
    take("Done")
    run.check_pages()


def accounts(run):
    """Accounts and addresses, a shared wallet, a slot without a card, and nobody there."""
    device = run.device({"list.wallet": (run.files / "list.wallet").read_bytes()})
    take, press, keep = device.take, device.press, lambda name: run.keep(device, name)
    device.unlock()
    take("Show the account", "Address type")
    keep("address-type")
    press("enter")
    keep("account-number")
    take("Go on", "Account")
    keep("account")
    take("Done")
    take("Show an address")
    take("Taproot (tb1p)", "Receiving account")
    keep("receiving-account")
    take("Go on", "Address 0")
    keep("address")
    address = "".join(device.page.rows[:4]).replace(" ", "")
    press("enter")
    keep("address-more")
    take("Show the QR code")
    # The code has capital letters, which make it smaller (BIP-173).
    code = read_code(keep("address-code"))
    require(code.lower() == address, f"The code has {code}, not {address}")
    press("enter")
    press("enter")
    take("Type the number", "Address number")
    for digit in "2147483648":
        take(digit)
    keep("number-too-large")
    take("Leave")
    press("enter")
    take("Back to the wallet")

    # Shared wallets.
    take("Shared wallets")
    keep("shared-wallets")
    take("Export this key")
    keep("shared-account")
    take("Leave")
    device.open("list.wallet", "Open from the card")
    through(run, device, "list")
    keep("leave-list")
    press("enter")
    device.read_through()
    take("Approve the list")
    keep("approve-now")
    take("Approve now", "Shared wallet 2 of 3")
    keep("shared-wallet")
    take("Save the approval", "Approval name: 0")
    keep("approval-name")
    device.type_text("Test wallet")
    keep("approval-saved")
    press("enter")
    take("Close shared wallet")
    device.open("wallet-Te..t.approval", "Open from the card")
    keep("saved-approval")
    press("enter")
    keep("open-wallet")
    take("Open the wallet")
    keep("open-now")
    take("Open now", "Shared wallet 2 of 3")
    take("Close shared wallet")
    take("Back")

    # Without a card, and without a person.
    device.remove_card()
    take("Sign a file", "The card")
    keep("no-card")
    press("enter")
    take("Switch off", "Switch off?")
    keep("switch-off")
    device.rest(295)
    device.expect("Switch off?")
    device.rest(10)
    keep("locked")
    run.check_pages()


def codes(run):
    """Payments, a list of signers and accounts as QR codes, without a card."""
    device = run.device()
    take, press, keep = device.take, device.press, lambda name: run.keep(device, name)
    device.unlock()
    for name, encoding, letters in (("payment", "2", 200), ("twelve", "Z", 2000)):
        content = run.file(name)
        pages, signed, _ = run.expected(content)
        parts = split(content, encoding, letters)
        first, *rest = parts[::-1]
        device.scan([first] * 2)
        require(device.page.note == f"Read: 1 of {len(parts)}", f"Twice the same part: {device.page}")
        keep(f"{name}-first")
        device.see([*rest[:1], first, *rest[1:]])
        chip.same_pages(device.read_through(), pages)
        device.approve("Signed")
        texts = device.codes(lambda page: keep(f"{name}-{page}"))
        require(join(texts) == signed, f"{name}: another file")
        print(f"{name}: {len(content)} bytes in {len(parts)} codes, {len(signed)} bytes back in {len(texts)}")
        device.expect("Signed")
        if len(texts) > 1:
            take("Show as QR codes", "The QR codes")
            keep("series")
            press("enter")
            before = device.page.note
            device.rest(0.5)
            require(device.page.note != before, f"The codes do not change by themselves: {device.page}")
            press("enter")
        take("Done")

    # What is no part of this file, and what is no text at all.
    parts, other = split(run.file("three"), "2", 200), split(run.file("twelve"), "2", 200)
    for text, says in ((other[0], "belongs to another file"), ("https://example.org", "is not a part of a file")):
        device.scan([parts[0], text])
        require(device.page.title == "Refused" and says in device.page.text, f"{device.page}")
        keep(f"refused-{says.split()[0]}")
        press("enter")
    device.scan([])
    keep("scan")
    device.see_strange()
    keep("unreadable")
    device.see(parts[:1])
    keep("readable")
    press("enter")
    device.expect(f"Wallet {FINGERPRINT}")
    device.camera_answers(False)
    take("Sign from QR codes", "The camera does not answer")
    keep("no-camera")
    press("enter")
    device.camera_answers(True)

    take("Show the account", "Address type")
    take("SegWit (tb1q)")
    take("Go on", "Account")
    [text] = device.codes(lambda page: keep("account"))
    require(text == run.descriptor("0"), f"Another account: {text}")
    take("Done")
    take("Shared wallets")
    take("Export this key")
    take("Go on")
    [text] = device.codes(lambda page: keep("key"))
    listed = (run.files / "list.wallet").read_text()
    require(text.startswith(f"[{FINGERPRINT}/48h/1h/0h/2h]") and text in listed, f"Another key: {text}")
    take("Done")
    device.scan([listed.strip()], "Open from a QR code")
    device.read_through()
    device.approve("Shared wallet 2 of 3")
    run.check_pages()


def buttons(run):
    """Whoever presses only one or two of the buttons signs and approves nothing, in whatever order."""
    files = {"payment.psbt": run.file("payment"), "list.wallet": (run.files / "list.wallet").read_bytes()}
    device = run.device(files)
    device.unlock()
    print(f"{device.presses} presses from the first page to the wallet")
    dice = random.Random(7)

    # The emulated board is slow. It shows that its buttons do the same as the keys of the simulator.
    pairs = [] if run.emulated else [["next", "enter"], ["previous", "enter"], ["previous", "next"]]

    def nothing(title, home, begin, done):
        """`title` is the page with the row that signs or approves, and `home` where the user started."""
        for pair in (["enter"], ["next"], ["previous"], *pairs):
            times, at_the_end = 0, 0
            while times < (12 if run.emulated else 40 if len(pair) == 1 else 200):
                if device.page.title == home:
                    begin()
                    device.read_through()
                    require(device.page.title == title and device.page.mark == "Back to the pages", f"{device.page}")
                device.press(dice.choice(pair))
                times += 1
                at_the_end += device.page.title == title
                require(not device.page.title.startswith(done), f"{pair}: {device.page}")
                if device.page.title == "Refused":
                    device.press("enter")
            print(f"{title} {times} times {' or '.join(pair)}, {at_the_end} of them on this page: nothing")
            require(device.files() == {**OTHERS, **files}, f"{pair} changed the card")
            while device.page.title != home:
                require(not device.page.title.startswith(done), f"{pair}, then Enter: {device.page}")
                if device.page.title in ("Refused", title) or device.page.title.endswith("now?"):
                    device.press("enter")
                elif "Leave" in device.cells()[0]:
                    device.take("Leave")
                elif "Not yet" in device.cells()[0]:
                    device.take("Not yet")
                else:
                    device.press("previous")
        # The rows do work, or all this would show nothing.
        begin()
        device.read_through()
        device.approve(done)

    nothing(SIGN, f"Wallet {FINGERPRINT}", lambda: device.open("payment.psbt"), "Signed")
    device.take("Done")
    device.take("Shared wallets")
    nothing(APPROVE, "Shared wallets", lambda: device.open("list.wallet", "Open from the card"), "Shared wallet 2 of 3")


JOURNEYS = {"message": message, "new-words": new_words, "typing": typing, "files": files, "accounts": accounts,
            "codes": codes, "buttons": buttons, "words-codes": words_codes,
            **chip.JOURNEYS}


def one(name, folder, where, tools):
    kind, _, rest = name.partition("-")
    run = Run(folder / (kind if kind == "payments" else name), where, tools)
    try:
        chip.WITH[kind](run, rest) if kind in chip.WITH else JOURNEYS[name](run)
        for device in run.devices:
            device.close()
    except (signer.Failure, AssertionError):
        traceback.print_exc()
        sys.exit(f"{name}: FAILED")
    finally:
        for device in run.devices:
            device.close(check=False)
    print(f"{name}: passed")


def several(names):
    """Each in a process of its own, JOBS at a time. What it says is in a file beside its pictures."""
    def start(name):
        began, log = time.time(), folder / f"{name}.log"
        with log.open("w") as output:
            code = subprocess.run([sys.executable, __file__, *sys.argv[1:4], name], stdout=output, stderr=output)
        failed = code.returncode != 0
        print(f"{'FAIL ' if failed else 'ok   '} {name} ({time.time() - began:.0f}s)", flush=True)
        if failed:
            print("\n".join(log.read_text().splitlines()[-40:]), flush=True)
        return failed

    folder = Path(sys.argv[3])
    folder.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
        sys.exit(any(list(pool.map(start, names))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("where", type=Path)
    parser.add_argument("tools", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("journeys", nargs="+")
    args = parser.parse_args()
    if len(args.journeys) > 1:
        several(args.journeys)
    one(args.journeys[0], args.folder.resolve(), args.where.resolve(), args.tools.resolve())


if __name__ == "__main__":
    main()
