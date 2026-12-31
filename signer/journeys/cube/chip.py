"""The journeys that need the emulated board: its card, its memories, its watchdog and its time."""
from pathlib import Path

from signer import require


def same_pages(seen, expected):
    """The display shows the core's texts in their order."""
    seen = [[title, *(row for row in rows if row)] for title, rows in seen]
    expected = [[row for row in page if row] for page in expected]
    require(seen == expected, f"Other pages: {[pair for pair in zip(seen, expected) if pair[0] != pair[1]][:2]}")


def sign(device):
    """From the first page of a review to the signed file on the card. Gives the pages, and its name."""
    pages = device.read_through()
    device.approve("Signed")
    device.take("Save to the card", "Saved")
    name = "".join(device.page.rows)
    device.press("enter")
    device.take("Done")
    return pages, name


def payments(run, folder):
    """Files from somewhere else, for ../../scripts/payments.py."""
    device = run.device({})
    device.unlock()
    for path in sorted(Path(folder).glob("*.psbt")):
        content = path.read_bytes()
        device.insert_card({path.name: content}, path.stem)
        device.open(path.name)
        pages, saved = sign(device)
        same_pages(pages, run.expected(content)[0])
        out = run.folder.parent / path.stem
        out.mkdir()
        (out / saved).write_bytes(device.files()[saved])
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


JOURNEYS = {}
# These have a word behind their name.
WITH = {"payments": payments, "times": times}
