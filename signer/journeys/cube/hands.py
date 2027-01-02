"""A person with the Cube's three buttons, who looks at the page before every press: on the simulator, which is
a window of this computer without the window, or on the emulated board of board.py."""
import re
import subprocess

from device import FINGERPRINT, PASSPHRASE, WORDS
from page import COLUMNS, Page
from wallet import paper, read_code

GROUPS = {"Small letters": "abcdefghijklmnopqrstuvwxyz", "Capital letters": "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
          "Digits and signs": "0123456789.,:;!?'\"-+*/=()@#$&%<>[]{}\\|^~`_ "}


class Hands:
    """`page` is what the display shows. `presses` counts."""
    page, presses = None, 0

    def press(self, button, times=1):
        """Presses, and looks at the page when it stands still."""
        raise NotImplementedError

    def settle(self):
        """Until the page stands still."""

    def turn(self, button):
        """Presses, and waits for another page. A QR code takes longer to paint than others."""
        before, tries = self.page, 0
        self.press(button)
        while str(self.page) == str(before):
            tries += 1
            assert tries < 20, f"The page stays: {self.page}"
            self.settle()

    def cells(self):
        """What can be marked, in the order of Next, and whether Next goes from the last to the first."""
        title, rows = self.page.title, self.page.rows
        if self.page.place is None:
            return [], False
        if self.page.enter == "Enter: take it":
            return "  ".join(row for row in rows[1:] if row).split() + ["Delete"], True
        if re.match(r"Word \d+$|24 words$", title):
            first = 1 if rows[1] else 2
        elif title.startswith(("Passphrase: ", "Approval name: ")):
            first = 1
        elif re.match(r"\d \d", rows[4]):
            first = 4
        else:
            first = self.page.place[0]
            while first and rows[first - 1]:
                first -= 1
            return [row for row in rows[first:] if row], False
        # Letters with a space between them, and words with two.
        found = [row.split(" ") if re.fullmatch(r"\S( \S)*", row) else re.split("  +", row) for row in rows[first:]]
        return [cell for cells in found for cell in cells if cell], True

    def mark(self, label):
        """Moves to these letters on the shorter way."""
        # A long menu shows six rows, and the next one when the mark is at an end.
        for button in ("next", "previous"):
            while label not in self.cells()[0] and re.match(r"Row ", self.page.note):
                before = self.page.note
                self.press(button)
                if self.page.note == before:
                    break
        cells, around = self.cells()
        assert label in cells, f"There is no {label}: {self.page}"
        ahead = cells.index(label) - cells.index(self.page.mark)
        if around and abs(ahead) > len(cells) / 2:
            ahead -= len(cells) if ahead > 0 else -len(cells)
        if ahead:
            self.press("next" if ahead > 0 else "previous", abs(ahead))
        assert self.page.mark == label, f"{label} is not marked: {self.page}"

    def take(self, label, title=None):
        self.mark(label)
        self.press("enter")
        self.expect(title)

    def expect(self, title):
        assert title is None or self.page.title == title, f"This is not {title!r}: {self.page}"

    def type_word(self, word):
        """Only letters that lead to a word are there. A few words that still fit come in a list."""
        for letter in word:
            if self.page.enter == "Enter: take it":
                break
            self.take(letter)
        self.take(word)

    def type_words(self, words):
        self.take("Type the words", "Word 1")
        for word in words:
            self.type_word(word)
        self.take("These are all words", "Passphrase: 0")

    def type_text(self, text):
        group = None
        for i, letter in enumerate(text):
            if group is None or letter not in GROUPS[group]:
                if group:
                    self.take("Other letters")
                group = next(name for name, letters in GROUPS.items() if letter in letters)
                self.take(group)
            self.take({" ": "Space"}.get(letter, letter))
            assert self.page.rows[0] == text[:i + 1][-COLUMNS:].rstrip(), self.page
        if group:
            self.take("Other letters")
        self.take("Go on")
        assert "".join(row.ljust(COLUMNS) for row in self.page.rows).rstrip() == (text.rstrip() or "There is none.")
        self.press("enter")

    def unlock(self, words=WORDS, passphrase=PASSPHRASE, fingerprint=FINGERPRINT):
        self.press("enter")
        self.type_words(words)
        self.type_text(passphrase)
        self.expect(f"Wallet {fingerprint}")

    def open(self, name, row="Sign a file"):
        """From this row to the first page behind the choice of the file."""
        self.take(row, "Which file?")
        while self.page.mark != name:
            before = self.page.note
            self.press("next")
            assert self.page.note != before, f"There is no {name}: {self.page}"
        self.press("enter")

    def read_through(self):
        """Every page of a review, up to the choice. Gives the title and the rows of each. The choice may stand
        below the text of the last page, and a signer of a shared wallet has a few pages with one number."""
        pages, last = [], 0
        while True:
            number, count = map(int, re.fullmatch(r"Page (\d+) of (\d+)", self.page.note).groups())
            title, rows = self.page.title, self.page.rows
            assert number in (last, last + 1) and (title, rows) not in pages, f"After page {last}: {self.page}"
            if self.page.place:
                assert number == count, f"The choice comes too early: {self.page}"
                return pages + [(title, rows[:3] + [""] * 3)] if any(rows[:3]) else pages
            pages.append((title, rows))
            last = number
            self.press("enter")

    def scan(self, texts, row="Sign from QR codes"):
        """Holds these codes before the camera, one after the other."""
        self.take(row, "Scan the QR codes")
        self.see(texts)

    def draw(self, path):
        """From the question after new words: every part of their code goes onto paper."""
        parts = self.parts()
        self.press("enter")
        self.expect("Is the drawing right?")
        return paper(parts, path)

    def parts(self):
        """All parts of the code, up to the last one."""
        self.take("Draw it on paper", "Keep this private")
        self.press("enter")
        parts = []
        while True:
            parts.append((self.page.title, self.page.part))
            if self.page.enter == "Enter: all is drawn":
                return parts
            self.press("next")

    def codes(self, keep):
        """The texts of all codes that it shows. `keep` saves a page, and gives its picture."""
        self.mark("Show as QR codes")
        self.turn("enter")
        count = 1
        if self.page.title == "The QR codes":
            self.turn("enter")
            self.turn("next")
            count = int(self.page.note.split()[-1])
        texts = {}
        for _ in range(count):
            texts[self.page.note] = read_code(keep(f"code-{self.page.note.lower().replace(' ', '-')}"))
            if count > 1:
                self.turn("next")
        self.turn("enter")
        assert len(texts) == count, f"Not all codes: {texts.keys()}"
        return list(texts.values())

    def approve(self, title):
        """From the last page of a review: *Sign the payment* and the like, then the row below *Not yet*."""
        row = next(row for row in self.page.rows if row.startswith(("Sign", "Approve", "Open")))
        self.take(row, f"{row}?")
        self.take(row.split()[0] + " now", title)


class Desk(Hands):
    """The simulator, with a new folder as the card."""

    def __init__(self, simulator, card, files):
        self.card = card
        card.mkdir(parents=True)
        for name, content in (files or {}).items():
            (card / name).write_bytes(content)
        self.process = subprocess.Popen([simulator, "--cube", card, "-"], stdin=subprocess.PIPE,
                                        stdout=subprocess.PIPE)
        self.look()

    def look(self):
        frame = self.process.stdout.read(19200)
        self.page = Page.of_frame(frame) if frame else None

    def step(self, line):
        self.process.stdin.write(f"{line}\n".encode())
        self.process.stdin.flush()
        self.look()

    def press(self, button, times=1):
        self.presses += times
        self.step(f"{dict(previous='left', next='right').get(button, button)} {times}")

    def rest(self, seconds):
        """Nobody presses anything."""
        self.step(f"tick {int(4 * seconds)}")

    def see(self, texts):
        codes = self.card.with_name("codes.txt")
        codes.write_bytes(b"\n".join(text if isinstance(text, bytes) else text.encode() for text in texts))
        self.step(f"scan {codes}")

    def see_paper(self, picture):
        self.see([read_code(picture)])

    def see_strange(self):
        """A code whose text is of a kind that the reader does not know."""
        self.step("garbled")

    def camera_answers(self, answers):
        self.step("unmute" if answers else "mute")

    def remove_card(self):
        self.card.rename(self.card.with_name("removed"))

    def files(self):
        return {path.name: path.read_bytes() for path in self.card.iterdir()}

    def close(self, check=True):
        self.process.stdin.close()
        self.process.stdout.close()
        self.process.wait()
