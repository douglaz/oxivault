"""The journeys that need the emulated board: its card, its memories, its watchdog and its time."""
import hashlib
import os
from pathlib import Path
import re
import subprocess

from board import MEMORY
from device import FINGERPRINT, PASSPHRASE, WORDS
from dice_reference import ROLLS, sentence
from signer import MASTER, OPEN, OTHERS, REFUSALS, require
from wallet import STANDARD, Secrets, SharedList, code_secrets, join, keys, read_code, split


def same_pages(seen, expected):
    """The display shows the core's texts in their order."""
    seen = [[title, *(row for row in rows if row)] for title, rows in seen]
    expected = [[row for row in page if row] for page in expected]
    require(seen == expected, f"Other pages: {[pair for pair in zip(seen, expected) if pair[0] != pair[1]][:2]}")


def save(device):
    """The name of the new file."""
    device.take("Save to the card", "Saved")
    name = "".join(device.page.rows)
    device.press("enter")
    return name


def sign(device):
    """From the first page of a review to the signed file on the card. Gives the pages, and its name."""
    pages = device.read_through()
    device.approve("Signed")
    name = save(device)
    device.take("Done")
    return pages, name


def payments(run, folder):
    """Files from somewhere else, for ../../scripts/payments.py. The name says the way there and back."""
    device = run.device({})
    device.unlock()
    for path in sorted(Path(folder).glob("*.psbt")):
        content = path.read_bytes()
        out = run.folder.parent / path.stem
        out.mkdir()
        if path.stem.startswith("codes"):
            device.scan(split(content, "Z", 2000))
        else:
            device.insert_card({path.name: content}, path.stem)
            device.open(path.name)
        same_pages(device.read_through(), run.expected(content)[0])
        device.approve("Signed")
        if path.stem.endswith("codes"):
            device.codes(lambda page: run.keep(device, page).rename(out / f"{page}-code.ppm"))
        else:
            saved = save(device)
            (out / saved).write_bytes(device.files()[saved])
        device.take("Done")
    for path in sorted((Path(folder) / "bad").glob("*.psbt")):
        content = path.read_bytes()
        device.insert_card({"bad.psbt": content}, f"bad-{path.stem}")
        device.open("bad.psbt")
        if path.stem == "signed":
            device.read_through()
            device.approve("Refused")
        device.expect("Refused")
        require(device.files() == {"bad.psbt": content}, f"{path.stem}: changed the card")
        print(f"{path.stem}: {' '.join(row for row in device.page.rows if row)}")
        device.press("enter")


def times(run, name):
    """How long somebody waits, in instructions of the core."""
    content = run.file(name)
    device = run.device({"a.psbt": content}, measure=True)
    device.unlock()
    device.command("sysbus.watchdog0 Hungry 0")

    def measure(what):
        """From the press to the next page, but the one with *One moment*."""
        device.hold("enter")
        before = device.value("sysbus.hart0 ExecutedInstructions")
        while device.title() in (None, device.page.title, "One moment"):
            device.run_for(0.01)
        count = device.value("sysbus.hart0 ExecutedInstructions") - before
        device.hold("enter", False)
        device.settle()
        print(f"time {what}: {count / 1e6:.1f} million instructions")

    device.take("Sign a file", "Which file?")
    measure(f"reading and checking {name}, {len(content)} bytes")
    pages = device.read_through()
    device.take("Sign the payment")
    device.mark("Sign now")
    measure(f"signing {name}")
    device.expect("Signed")
    device.take("Save to the card")
    device.expect("Saved")
    same_pages(pages, run.expected(content)[0])
    require(run.expected(content)[1] in device.files().values(), "The card has another file")
    hungry, stack = device.value("sysbus.watchdog0 Hungry"), device.value("cube_stack")
    print(f"{name}: no food for the watchdog for {hungry} ms at 100 million instructions in a second, "
          f"{stack} bytes of stack")
    # The watchdog bites after 2.58 s.
    require(hungry < 900 and 3 * stack < 2 * 65_536, "Too near to a new start, or to the end of the stack")


def search(device, secrets, when, allowed=()):
    """Nothing of these secrets is anywhere, but for the kinds that are allowed in the general memory. Says whether
    there are some, both through the cache and past it."""
    memories = {name: device.dump(name) for name in MEMORY}
    memories |= {name: (device.directory / name).read_bytes() for name in ("flash.bin", "serial.log", "card.img")
                 if (device.directory / name).exists()}
    found = {name: secrets.find(memory) for name, memory in memories.items()}
    found = {name: kinds for name, kinds in found.items() if kinds}
    print(f"{when}: {found or 'nothing secret'}")
    for name, kinds in found.items():
        require(name in ("sram", "past") and set(kinds) <= set(allowed), f"{when}: {kinds} in {name}")
    others = memories["aisram"] + memories["past"][MEMORY["sram"]:]
    require(not any(others), f"{when}: something is in the memory of the neural network's processor")
    asleep = device.value("sysbus.hart1 PC")
    require(asleep in (0x80000050, 0x80000054, 0x1004, 0x1008), f"The second core is awake, at {asleep:#x}")
    return {"sram", "past"} <= found.keys()


def nothing_shown(device, words, when):
    """None of the words is on the display, by its dots and not by what the program says."""
    text = str(device.page)
    require(not [word for word in words if word in text] and PASSPHRASE not in text, f"{when}: {text}")


def pictures(device):
    """What the memory has of the camera's pictures: the last one, and the dark dots that the reader made of it."""
    at = device.symbol("__picture") - 0x80000000
    past = device.dump("past")
    # From the middle of a finder on: dark, light and dark.
    dots = re.search(rb"\x01{12,}\x00{4,}\x01{4,}", device.dump("sram") + past)
    return any(past[at:at + 640 * 480 * 2]), dots is not None


def scanning(run, device):
    """Leaves the page for scanning in two ways, and then stays there in the middle of a file."""
    def look(text):
        device.show(text)
        device.take("Sign from QR codes", "Scan the QR codes")
        device.run_for(1)

    def over(title):
        device.settle(1)
        device.expect(title)
        require(not device.camera()[0], f"{title}: the camera is on")
        require(pictures(device) == (False, False), f"{title}: a picture stays in the memory")

    require(pictures(device) == (False, False), "There is a picture before the first one")
    look(split(run.file("twelve"), "Z", 2000)[0])
    before = device.camera()[1]
    device.run_for(3)
    speed = (device.camera()[1] - before) / 3
    print(f"{speed:.1f} pictures of a large code in a second at 100 million instructions")
    # As many instructions as the chip has with 3.9 cycles for each.
    require(speed >= 3, "Too slow for a person")
    device.hold("enter")
    device.run_for(0.045)
    device.hold("enter", False)
    over(f"Wallet {FINGERPRINT}")
    first, second, *_ = split(run.file("payment"), "2", 200)
    look(first)
    device.command("sysbus.watchdog0 Hungry 0")
    device.command("sysbus.dvp SetSilent true")
    over("The camera does not answer")
    require(device.value("sysbus.watchdog0 Hungry") < 900, "The watchdog was hungry")
    device.command("sysbus.dvp SetSilent false")
    device.press("enter")
    look(second)
    device.settle()
    require(device.page.note == "Read: 1 of 5" and device.camera()[0], f"{device.page}")
    require(pictures(device) == (True, True), "The search does not find the picture")
    # The person sees what the camera sees. ZBar also reads a mirror image, but `hands-on` knows each dot.
    live = device.directory / "live.pgm"
    rows = [bytes(dot for dot in row for _ in range(3)) for row in device.page.view for _ in range(3)]
    live.write_bytes(b"P5\n480 480\n255\n" + b"".join(rows))
    require(read_code(live) == second, "The live picture has another code")


def leave(run, what):
    """PLACE-END: nothing of a secret is left, wherever the user was, and however it ends."""
    place, end = what.split("-")
    secret, words = Secrets(WORDS, PASSPHRASE), WORDS
    device = run.device({"payment.psbt": run.file("payment"), "tap.psbt": run.file("tap-1"),
                         "list.wallet": (run.files / "list.wallet").read_bytes()})
    if place == "typed":
        device.press("enter")
        device.take("Type the words", "Word 1")
        for word in WORDS:
            device.type_word(word)
        require(search(device, secret, "with all words typed", ("the words", "the letters")),
                "The search does not find the words where they are")
    elif place == "code":
        code_secrets(secret, words)
        device.press("enter")
        device.take("Scan the words", "Scan the words")
        device.see([STANDARD])
        device.expect("Keep these private")
        require(pictures(device) == (False, False), "A picture of the code stays in the memory")
        device.press("enter")
        device.expect("Words 1 to 6")
        require(search(device, secret, "with the words of a code", ("the words", "the letters")),
                "The search does not find the words where they are")
    elif place == "backup":
        code_secrets(secret, words)
        device.unlock()
        device.take("Check a backup")
        device.take("Scan the words", "Scan the words")
        device.see([STANDARD])
        device.type_text(PASSPHRASE)
        device.expect("The backup is right")
        require(search(device, secret, "with the result", MASTER), "The search does not find the keys")
        device.press("enter")
        require(search(device, secret, "after the check of a backup", MASTER), "The search does not find the keys")
    elif place == "part":
        rolls = ROLLS[:50]
        words = sentence(hashlib.sha256(rolls).digest()[:16])
        secret = Secrets(words, PASSPHRASE)
        device.press("enter")
        device.take("New words from dice", "How many words?")
        device.take("12 words", "Throw the dice")
        for digit in rolls.decode():
            device.take(digit)
        device.take("Make", "Keep these private")
        device.press("enter", 3)
        for word in words:
            device.type_word(word)
        device.take("These are all words", "Draw them as a code?")
        code_secrets(secret, words, device.parts())
        # A row of dots through the squares of the part that is shown.
        device.press("previous", 12)
        device.expect("Hide this: C3, 13 of 25")
        row = device.page.part_dots
        secret.parts[bytes(sum(dot << 6 - 2 * i for i, dot in enumerate(row[x:x + 4])) for x in range(0, 240, 4))] = \
            "the picture"
        image = run.image.read_bytes()
        secret.parts = {part: what for part, what in secret.parts.items() if part not in image}
        shown = ("the words", "the letters", "the digits", "the squares", "the picture")
        require(search(device, secret, "with a part of the code", shown), "The search does not find the code")
    elif place == "dice":
        rolls = ROLLS[:99]
        words = sentence(hashlib.sha256(rolls).digest())
        secret = Secrets(words, PASSPHRASE)
        secret.add("the throws", rolls, False)
        secret.add("the number of the dice", hashlib.sha256(rolls).digest())
        # The program has a list of all words. Some of these are long, or beside each other in it.
        image = run.image.read_bytes()
        secret.parts = {part: what for part, what in secret.parts.items() if part not in image}
        device.press("enter")
        device.take("New words from dice", "How many words?")
        device.take("24 words", "Throw the dice")
        for digit in rolls.decode():
            device.take(digit)
        device.take("Make", "Keep these private")
        device.press("enter")
        seen = [row.split() for row in device.page.rows]
        require(seen == [[str(i), word] for i, word in enumerate(words[:6], 1)], f"Other words: {device.page}")
    else:
        device.unlock()
        nothing_shown(device, WORDS, "with a wallet")
        for name in ("payment.psbt", "tap.psbt"):
            device.open(name)
            sign(device)
        device.take("Show an address", "Address type")
        device.take("SegWit (tb1q)")
        device.take("Go on", "Address 0")
        device.press("enter")
        device.take("Back to the wallet")
        require(search(device, secret, "with a wallet after two payments", OPEN), "The search does not find the keys")
        if place == "scan":
            scanning(run, device)
        if place == "shared":
            device.take("Shared wallets")
            device.open("list.wallet", "Open from the card")
            device.read_through()
            device.approve("Shared wallet 2 of 3")
            require(search(device, secret, "with a shared wallet", MASTER), "The search does not find the keys")
    # What is no secret goes as well.
    file = run.file("tap-1")
    if place == "wallet":
        require(file in device.dump("sram") and file in device.dump("past"), "The payment is not where it was read")

    # The general memory behind the program is wiped on a restart or switch-off.
    marks = [] if end in ("forget", "quiet") else [0x80300000]
    for mark in marks:
        device.command(f"sysbus WriteDoubleWord {mark} 0x5EC2E700")
    accelerator = (0x80600000, 0x40600000) if end == "reset" and place == "typed" else ()
    for view in accelerator:
        device.command(f"sysbus WriteDoubleWord {view} 0x5EC2E700")
    # Until now the memory has only what the program has sent past the cache. Now it has everything.
    device.command("cube_write_back")
    restarts = device.log.count("Watchdog 0 reset")
    if end == "forget":
        device.take("Forget the words", "Forget the words?")
        device.take("Forget them", "Oxivault signer")
    elif end == "quiet":
        if place == "wallet":
            device.hold("next")
        device.rest(295)
        require(device.page.title != "Locked", "Too early")
        device.rest(15)
        require(device.page.title == "Locked", f"Five quiet minutes: {device.page}")
        if place == "wallet":
            device.hold("next", False)
    elif end in ("off", "silent"):
        if end == "silent":
            device.command("sysbus.i2c0 Stall")
        device.take("Switch off", "Switch off?")
        device.take("Switch off", "Switched off")
        run.keep(device, "switched-off")
        search(device, secret, "with the last page")
        shown = device.page
        device.rest(2)
        if end == "silent":
            for button in ("enter", "next", "previous"):
                device.press(button)
                device.rest(3)
            require(device.page is shown, f"It does not stay off: {device.page}")
        else:
            require(device.OFF in device.log and device.page is None, f"Not off: {device.page}")
    else:
        if end == "crash":
            # Nothing but zeros, which are no instruction.
            device.command("sysbus.hart0 PC 0x80400000")
        elif end == "hang":
            # A jump to itself.
            device.command("sysbus WriteDoubleWord 0x80400000 0x6f")
            device.command("sysbus.hart0 PC 0x80400000")
        else:
            device.command("machine Reset")
        device.rest(4)
        device.expect("Oxivault signer" if end == "reset" else "Started again")
        if end != "reset":
            run.keep(device, "started-again")
    if end in ("crash", "hang"):
        kept = device.value("cube_mark_at_reset") != 0
        require(kept == (end == "hang"), f"{end}: the restart found the memory {'as it was' if kept else 'wiped'}")
    for mark in marks:
        for view in (mark, mark - 0x40000000):
            require(device.value(f"sysbus ReadDoubleWord {view}") == 0, f"{end} leaves the memory at {view:#x}")
    if accelerator:
        require(device.value("sysbus ReadDoubleWord 0x50440018") & 0x300 == 0, "PLL1 was started")
        for view in accelerator:
            require(device.value(f"sysbus ReadDoubleWord {view}") == 0x5EC2E700,
                    f"Startup touched accelerator SRAM at {view:#x}")
            # Remove the monitor's marker before checking the rest of memory.
            device.command(f"sysbus WriteDoubleWord {view} 0")
    require(device.log.count("Watchdog 0 reset") - restarts == (end == "hang"), "Another kind of start")
    nothing_shown(device, words, f"after {end}")
    search(device, secret, f"{place}, after {end}")
    require(pictures(device) == (False, False), f"{end}: a picture stays in the memory")
    require(file not in device.memory(), "The payment is still there")
    run.check_pages("leave")


def refusals(run):
    """Files that are not signed, and cards that do not work."""
    files = {f"{name}.psbt": run.file(name) for name in REFUSALS}
    device = run.device(files)
    device.unlock()

    def says(title, text, name):
        require(device.page.title == title and text in device.page.text, f"{name}: {device.page}")
        run.keep(device, name)
        device.press("enter")

    for name, why in REFUSALS.items():
        device.open(f"{name}.psbt")
        says("The card" if name == "too-large" else "Refused", why, name)
    require(device.files() == {**OTHERS, **files}, "The card differs")
    device.insert_card({}, "empty")
    device.take("Sign a file")
    says("No file", "", "no-file")
    device.insert_card({}, "blank")
    (device.directory / "blank.img").write_bytes(bytes(1 << 26))
    device.take("Sign a file")
    says("The card", "must have FAT format", "no-format")
    # The card does not answer in the middle of a file.
    device.insert_card({"payment.psbt": run.file("payment")}, "stalled")
    device.take("Sign a file", "Which file?")
    # A bit in the master boot record's unused boot code changes on the way to the signer.
    device.command("cube_corrupt_card_read")
    device.take("payment.psbt")
    require(device.page.title == "The card" and "does not answer as it should" in device.page.text,
            f"bad-crc: {device.page}")
    device.press("enter")
    device.open("payment.psbt")
    device.read_through()
    device.approve("Signed")
    device.command("cube_stall_card")
    device.take("Save to the card", "The card")
    run.keep(device, "card-stalled")
    run.check_pages()


# The block, the byte and the length of a torn sector where a save stops. See interruptions.py for the order of
# the blocks.
POINTS = [(1, 1, 0), (1, 265, 0), (2, 526, 0), (3, 265, 0), (4, 525, 16), (5, 523, 0), (5, 526, 0), (6, 265, 0),
          (7, 526, 0)]


def stopped(run, device, point, power):
    """One save that ends too early. Everything else on the card is as before, and the new file is there or not."""
    name, signed = "payment-signed.psbt", run.expected(run.file("payment"))[1]
    files = {**OTHERS, "payment.psbt": run.file("payment")}
    device.insert_card(files)
    device.command("cube_interrupt_write {} {} {} {}".format(*point, str(power).lower()))
    device.take("Save to the card")
    title = device.page.title
    device.remove_card()
    now = device.files()
    there = now.pop(name, None)
    require(now == files and there in (None, signed), f"{point}: the card is damaged")
    require(title == "Oxivault signer" if power else title == "The card" or there and title == "Saved",
            f"{point}: {device.page}")
    print(f"{'power' if power else 'card'} away at {point}: {title}, the new file is "
          f"{'there' if there else 'not there'}")
    return there is not None


def pulled(run):
    """The card is pulled out while the signed file is written. It is good for another try."""
    device = run.device({"payment.psbt": run.file("payment")})
    device.unlock()
    device.open("payment.psbt")
    device.read_through()
    device.approve("Signed")
    seen = set()
    for point in POINTS:
        there = stopped(run, device, point, False)
        seen.add(there)
        device.press("enter")
        device.command(f"cube_insert_card @{device.directory / 'card.img'} {1 << 26}")
        device.take("Save to the card", "Saved")
        saved = "".join(device.page.rows)
        require(saved == f"payment-signed{'-2' * there}.psbt" and saved in device.files(), f"{device.page}")
        device.press("enter")
    require(len(seen) == 2, "All points on one side")


def power(run, which):
    """The power fails while the signed file is written."""
    device = run.device({"payment.psbt": run.file("payment")})
    device.unlock()
    device.open("payment.psbt")
    device.read_through()
    device.approve("Signed")
    stopped(run, device, POINTS[int(which)], True)
    search(device, Secrets(WORDS, PASSPHRASE), "after the power has failed")


def receiving(run):
    """Accounts and addresses, compared with the command line, and read from the code by somebody else."""
    device, high = run.device({}), 2**31 - 1
    device.unlock()
    lines = " ".join(WORDS) + "\n" + PASSPHRASE + "\n"

    def number(value):
        for digit in str(value):
            device.take(digit)
        device.take("Go on")

    for purpose, kind, option in ((84, "SegWit (tb1q)", []), (86, "Taproot (tb1p)", ["--taproot"])):
        def check(index):
            address = subprocess.run([run.tool, "address", *option, "1", str(index)], input=lines, text=True,
                                     capture_output=True, check=True).stdout.strip()
            require(device.page.title == f"Address {index}" and "".join(device.page.rows).replace(" ", "") ==
                    f"{address}m/{purpose}h/1h/1h/0/{index}", f"{device.page}, not {address}")
            device.press("enter")
            device.take("Show the QR code")
            code = read_code(run.keep(device, f"code-{purpose}-{index}"))
            require(code.lower() == address, f"The code has {code}, not {address}")
            device.press("enter", 1)

        device.take("Show an address", "Address type")
        device.take(kind, "Receiving account")
        number(1)
        check(0)
        device.press("next")
        check(1)
        device.press("enter")
        device.take("Type the number", "Address number")
        number(high)
        check(high)
        device.press("enter")
        device.take("Back to the wallet", f"Wallet {FINGERPRINT}")
        device.take("Show the account", "Address type")
        device.take(kind, "Account for watching")
        number(1)
        device.take("Save to the card", "Saved")
        saved = "".join(device.page.rows)
        require(device.files()[saved].decode() == run.descriptor("1", *option), "Another account")
        device.press("enter")
        device.take("Done")
        search(device, Secrets(WORDS, PASSPHRASE), f"after leaving {kind}", OPEN)
    run.check_pages()


def shared(run):
    """A shared wallet: its list, the saved approval, an address and two payments, as Bitcoin Core has seen them."""
    fixtures = Path(os.environ["SHARED_JOURNEY_FILES"])
    read = lambda name: (fixtures / name).read_bytes()
    title, menu = "Shared wallet 2 of 3", "Open from the card"
    device = run.device({"list.wallet": read("sparrow.wallet"), "wrong.wallet": read("wrong-key.wallet"),
                         "first.psbt": read("first.psbt")})
    listed = SharedList(read("list.wallet"), read("address.txt").decode())
    secret = Secrets(WORDS, PASSPHRASE)
    device.unlock()
    device.open("first.psbt")
    require("Shared wallets" in device.page.text, f"It does not say which wallet to open: {device.page}")
    device.press("enter")
    device.take("Shared wallets")
    device.open("wrong.wallet", menu)
    device.expect("Refused")
    device.press("enter")

    # The key for the others.
    device.take("Export this key")
    device.take("Go on")
    device.take("Save to the card", "Saved")
    key = b"[" + read("list.wallet").split(b"[", 1)[1].split(b"/<0;1>/*", 1)[0]
    require(device.files()["".join(device.page.rows)] == key, "Another key on the card")
    device.press("enter")
    device.take("Done")

    device.open("list.wallet", menu)
    pages = device.read_through()
    text = "".join(row.replace(" ", "") for _, rows in pages for row in rows)
    require(listed.find(device.memory()), "The open list is not found")
    require("tpub" in text, "The pages have no keys")
    device.approve(title)
    device.take("Save the approval", "Approval name: 0")
    device.type_text("Test")
    device.expect("Saved")
    name = "".join(device.page.rows)
    approval = device.files()[name]
    device.press("enter")
    device.take("Close shared wallet")
    require(not listed.find(device.memory()), "The list stays in the memory")
    search(device, secret, "after closing the shared wallet", MASTER)

    # The code of the approval counts, and the list that it belongs to.
    at = 8 + approval[7]
    for what, data in (("name", approval[:8] + bytes([approval[8] ^ 1]) + approval[9:]),
                       ("list", approval[:at + 64] + read("changed.wallet"))):
        device.insert_card({"saved.approval": data}, f"wrong-{what}")
        device.open("saved.approval", menu)
        device.expect("Approval code is wrong")
        run.keep(device, f"wrong-{what}")
        device.take("Leave") if "Leave" in device.cells()[0] else device.take("Cancel")
    # The payments are others in each run of regtest.sh, and so are their codes.
    run.check_pages()
    for payment in ("first", "last"):
        device.insert_card({"saved.approval": approval, "payment.psbt": read(f"{payment}.psbt")}, payment)
        device.open("saved.approval", menu)
        device.read_through()
        device.approve(title)
        device.take("Show an address", "Address 0")
        address = "".join(device.page.rows[:4]).replace(" ", "")
        require(address == read("address.txt").decode(), f"Another address: {address}")
        device.press("enter")
        device.take("Back to the wallet")
        # regtest.sh has Bitcoin Core mine the last one.
        if payment == "last":
            device.scan(split(read("last.psbt"), "Z", 2000))
            device.read_through()
            device.approve("Signed")
            signed = join(device.codes(lambda page: run.keep(device, f"shared-{page}")))
            device.take("Done")
        else:
            device.open("payment.psbt")
            name = sign(device)[1]
            signed = device.files()[name]
        require(signed == read(f"{payment}.signed"), f"{payment}: another file")
        device.take("Close shared wallet")
        require(not listed.find(device.memory()), "The list stays in the memory")
        search(device, secret, f"after the {payment} payment", MASTER)


def presses(run):
    """Presses that are none, a button that is held, and presses while the program works."""
    device = run.device({"payment.psbt": run.file("payment"), "long.psbt": run.file("time-64-2-0")})
    first = device.page
    # Shorter than any finger, or two buttons at once.
    for milliseconds in range(1, 13):
        device.hold("enter")
        device.run_for(milliseconds / 1000)
        device.hold("enter", False)
        device.run_for(0.02)
    device.settle()
    require(device.page is first, "It has felt a press of some milliseconds")
    device.unlock()
    for pair in (("enter", "next"), ("previous", "enter"), ("next", "previous")):
        before = device.page
        for button in pair:
            device.hold(button)
        device.run_for(0.2)
        for button in pair:
            device.hold(button, False)
        device.settle()
        print(f"{' and '.join(pair)} at once: {before.mark} to {device.page.mark}")
        require(device.page.title == before.title, f"Two buttons at once have chosen: {device.page}")

    def hold(button, seconds):
        device.hold(button)
        device.run_for(seconds)
        device.hold(button, False)
        device.settle()

    device.mark("Show an address")
    hold("enter", 3)
    device.expect("Address type")
    device.press("enter")
    device.take("Leave", f"Wallet {FINGERPRINT}")
    hold("next", 3)
    require(device.page.mark == device.cells()[0][-1], f"Next that is held does not repeat: {device.page}")
    hold("previous", 3)
    require(device.page.mark == device.cells()[0][0], f"Previous that is held does not repeat: {device.page}")
    device.open("payment.psbt")
    hold("next", 5)
    device.expect("Sign this transaction?")
    require(device.page.mark == "Leave, do not sign", f"{device.page}")
    hold("previous", 0.5)
    for button in ("enter", "next", "previous", "enter"):
        hold(button, 5)
        require(device.page.title != "Signed" and not device.page.title.endswith("now?"), f"{button}: {device.page}")
    require(len(device.files()) == 3, "Something was signed")

    # Presses while the program signs, and one that lasts until it is ready.
    device.take("Not yet")
    device.take("Leave, do not sign", "Refused")
    device.press("enter")
    device.open("long.psbt")
    device.read_through()
    device.take("Sign the payment")
    device.mark("Sign now")
    for _ in range(4):
        device.hold("enter")
        device.run_for(0.3)
        device.hold("enter", False)
        device.run_for(0.2)
    require(device.title() == "One moment", "The work was over too early for this")
    device.hold("next")
    device.settle()
    device.run_for(0.3)
    device.hold("next", False)
    device.settle()
    require(device.page.title == "Signed" and device.page.mark == "Save to the card" and len(device.files()) == 3,
            f"A press during the work counts: {device.page}")


DOCS = Path(__file__).resolve().parents[2] / "docs"


def hands_on(run):
    """Steps 5 to 10 of ../../docs/first-maix-cube.md with its files. The pictures there must be the ones that come
    here. ../cube/back.py has the installation and the way back."""
    device = run.device({"payment.psbt": (DOCS / "first-device/payment.psbt").read_bytes()})
    print(f"signer.bin has the digest {hashlib.sha256(run.image.read_bytes()).hexdigest()}")

    def picture(name):
        png = run.keep(device, name).with_name(f"{name}.png")
        there = DOCS / "first-maix-cube" / png.name
        dots = lambda path: subprocess.run(["magick", path, "-depth", "8", "rgb:-"], capture_output=True).stdout
        subprocess.run(["magick", device.directory / "now.ppm", png], check=True)
        if not there.exists() or dots(there) != dots(png):
            others.append(str(png))
        return png

    others = []
    picture("first")
    device.press("enter")
    device.take("Type the words", "Word 1")
    device.take("l")
    picture("letters")
    device.take("Delete letter")
    for word in WORDS:
        device.type_word(word)
    device.take("These are all words", "Passphrase: 0")
    device.type_text(PASSPHRASE)
    device.expect("Wallet 1ddb040f")
    print(f"{device.presses} presses from the first page to the wallet, with one letter taken back")
    picture("wallet")
    device.take("Show the account")
    device.take("SegWit (tb1q)")
    device.take("Go on")
    device.take("Save to the card", "Saved")
    require(device.files()["".join(device.page.rows)].decode() == run.descriptor("0"), "Another account")
    device.press("enter")
    device.take("Done")
    device.take("Show an address")
    device.take("SegWit (tb1q)")
    device.take("Go on", "Address 0")
    picture("address")
    device.press("enter")
    device.take("Back to the wallet")
    device.open("payment.psbt")
    device.read_through()
    picture("sign")
    device.press("previous")
    device.press("enter")
    picture("sign-now")
    device.press("next")
    device.press("enter")
    device.expect("Signed")
    device.take("Save to the card", "Saved")
    signed = (DOCS / "first-device/payment-signed.psbt").read_bytes()
    require(device.files()["payment-signed.psbt"] == signed, "Another signed file than in the guide")
    device.press("enter")
    device.take("Done")
    device.remove_card()
    first, *rest = split((DOCS / "first-device/payment.psbt").read_bytes(), "Z", 300)
    device.show(first)
    device.take("Sign from QR codes", "Scan the QR codes")
    device.settle(1)
    picture("scan")
    device.see(rest)
    device.read_through()
    device.approve("Signed")
    texts = device.codes(lambda name: picture("codes") if name == "code-part-1-of-2" else run.keep(device, name))
    require(join(texts) == signed, "Another signed file by QR codes")
    device.take("Done")
    device.take("Switch off")
    device.take("Switch off", "Switched off")
    picture("off")
    device.rest(2)
    require(device.OFF in device.log and device.page is None, "It does not switch off")
    require(not others, f"The guide has other pictures than {', '.join(others)}")


JOURNEYS = {"hands-on": hands_on, "refusals": refusals, "pulled": pulled, "receiving": receiving, "shared": shared,
            "presses": presses}
# These have a word behind their name.
WITH = {"payments": payments, "times": times, "leave": leave, "power": power}
