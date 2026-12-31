#!/usr/bin/env python3
"""signing.py WHERE TOOLS FOLDER JOURNEY...: the signer on the Maix Cube. WHERE is the simulator, or the image of
the signer for the emulated board. Every journey reads the pages from the dots of the display, and presses the
three buttons. TOOLS is the same as for ../disco/signer.py."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import random
import sys
import traceback

HERE = Path(__file__).resolve().parent
sys.path[1:1] = [str(HERE.parent / "disco"), str(HERE.parents[1] / "scripts")]
from device import FINGERPRINT, PASSPHRASE, WORDS  # noqa: E402
from dice_reference import ROLLS, sentence  # noqa: E402
from hands import Desk  # noqa: E402
import signer  # noqa: E402
from signer import OTHERS, require  # noqa: E402
from wallet import keys, read_code  # noqa: E402

PICTURES = json.loads((HERE / "pages.json").read_text())
SIGN, APPROVE = "Sign this transaction?", "Approve shared wallet"


class Run(signer.Run):
    """What a journey is started with. `expected` and the rest are those of the other board."""

    def __init__(self, folder, where, tools):
        super().__init__(folder, None, where, tools)
        self.pages, self.kept = {}, 0

    def device(self, files=None):
        folder = self.folder / f"device-{len(self.devices) + 1}"
        files = None if files is None else {**OTHERS, **files}
        self.devices.append(Desk(self.image, folder / "card", files))
        return self.devices[-1]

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

    def check_pages(self):
        for name, page in self.pages.items():
            require(PICTURES.get(name) == page, f"{name} has changed: {page[0]}")


def pages(run):
    """Every kind of page once, but for those that only a board has."""
    names = ("payment", "outputs", "no-payment", "everything", "refusals")
    files = {f"{name}.psbt": run.file(name) for name in names}
    files |= {"a-name-that-does-not-fit-into-one-row.psbt": run.file("payment"),
              "list.wallet": (run.files / "list.wallet").read_bytes()}
    device = run.device(files)
    take, press, keep = device.take, device.press, lambda name: run.keep(device, name)

    def through(name):
        """The pages of a review, and back from the last one to the page before."""
        for number in itertools.count(1):
            keep(f"{name}-{number}")
            if device.page.place:
                break
            press("enter")
        take("Back to the pages")
        require(str(device.page) == run.pages[f"{name}-{number - 1}"][0], f"Another page: {device.page}")
        while not device.page.note.startswith("Page 1 "):
            press("previous")
        press("previous")

    keep("first")
    press("enter")
    keep("start")

    # New words. The throws are far from chance, then good.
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
    take("Cancel", "Oxivault signer")

    # Words that are typed, with mistakes.
    device.take("Type the words", "Word 1")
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
    device.unlock()
    keep("wallet")

    # Files.
    take("Sign a file", "Which file?")
    keep("files")
    press("next", 9)
    keep("files-end")
    press("previous", 9)
    press("enter")
    for name in ("outputs", "no-payment", "everything"):
        device.open(f"{name}.psbt")
        through(name)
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

    # Accounts and addresses.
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
    through("list")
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
    device.rest(299)
    device.expect("Switch off?")
    device.rest(1)
    keep("locked")
    run.check_pages()
    require(not any(word in page for page, _ in run.pages.values() for word in ("scan", "Scan", "as QR codes")),
            "A page tells of something that the Cube has not")
    missing = [name for name in PICTURES if name not in run.pages and not name.startswith("board-")]
    require(not missing, f"These pages did not come: {missing}")
    print(f"{len(run.pages)} pages, each as it was when somebody looked at it")


def buttons(run):
    """Whoever presses only one or two of the buttons signs and approves nothing, in whatever order."""
    files = {"payment.psbt": run.file("payment"), "list.wallet": (run.files / "list.wallet").read_bytes()}
    device = run.device(files)
    device.unlock()
    print(f"{device.presses} presses from the first page to the wallet")
    dice = random.Random(7)

    def nothing(title, home, begin, done):
        """`title` is the page with the row that signs or approves, and `home` where the user started."""
        for pair in (["enter"], ["next"], ["previous"], ["next", "enter"], ["previous", "enter"],
                     ["previous", "next"]):
            times, at_the_end = 0, 0
            while times < (40 if len(pair) == 1 else 200):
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


JOURNEYS = {"pages": pages, "buttons": buttons}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("where", type=Path)
    parser.add_argument("tools", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("journeys", nargs="+")
    args = parser.parse_args()
    for name in args.journeys:
        run = Run(args.folder.resolve() / name, args.where.resolve(), args.tools.resolve())
        try:
            JOURNEYS[name](run)
            for device in run.devices:
                device.close()
        except (signer.Failure, AssertionError):
            traceback.print_exc()
            parser.exit(1, f"FAIL {name}\n")
        finally:
            for device in run.devices:
                device.close(check=False)
        print(f"{name}: passed")


if __name__ == "__main__":
    main()
