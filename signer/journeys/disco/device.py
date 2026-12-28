"""The board under the hands of a user: Renode runs while the journey looks at the panel and touches what it
sees there."""
from pathlib import Path
import os
import re
import subprocess

from journey import Board, CARD_SIZE, Failure, require
from reader import BIG, Page

SIGNER = Path(__file__).resolve().parents[2]
WORDS = "legal winner thank year wave sausage worth useful legal winner thank yellow".split()
PASSPHRASE = "TREZOR"
FINGERPRINT = "1ddb040f"
DONE = "@@@ DONE"
LAYERS = {"abc": "abcdefghijklmnopqrstuvwxyz", "ABC": "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
          "123": "1234567890.,:;!?'\"-+*/=()@#$&%", "{|}": "<>[]{}\\|^~`_"}


class Device(Board):
    """`page` is what the panel shows. Everything that uses `tap` finds it there first."""

    def __init__(self, directory, panel, image, card=None, prepare=(), **options):
        super().__init__(directory, panel, **options)
        self.process, self.log, self.saved, self.page = None, "", 0, None
        # What the models may complain about. After a reset the panel is dark for a while.
        self.allowed = ["The panel has received no frame"]
        self.image = image
        self.card_image = directory / "card.img"
        if card is not None:
            make_card(self.card_image, card)
            self.command(f"sysbus.sd Insert @{self.card_image} {CARD_SIZE}")
        self.commands += prepare
        self.load(image)
        temp = directory / "tmp"
        temp.mkdir(exist_ok=True)
        # On the console the log would come in the middle of the answers.
        self.process = subprocess.Popen(
            ["renode", "--disable-gui", "--console", "--plain", "--hide-log", "-P", "-1",
             "--config", directory / "renode.config"],
            cwd=temp, env=dict(os.environ, TMPDIR=str(temp), DOTNET_EnableDiagnostics="0"),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.log_file = None
        # The monitor repeats what it is told. A variable keeps the mark out of that.
        self.process.stdin.write(f'$done="{DONE}"\n'.encode())
        self.process.stdin.flush()
        while DONE not in self.process.stdout.readline().decode(errors="replace"):
            pass
        self.command(f"logFile @{directory / 'renode.log'} true")
        self.log_file = (directory / "renode.log").open(errors="replace")
        for line in self.commands:
            self.command(line)

    def command(self, line):
        """The answer of the monitor."""
        if self.process is None:
            self.commands.append(line)
            return None
        self.process.stdin.write(f"{line}\necho $done\n".encode())
        self.process.stdin.flush()
        answer = ""
        while DONE not in answer:
            got = self.process.stdout.readline().decode(errors="replace")
            require(got, f"Renode ended at {line}")
            answer += got
        for bad in ("There was an error executing command", "No such command", "Could not"):
            require(bad not in answer, f"{line}: {answer[-600:]}")
        self.read_log()
        return answer.replace("(monitor)", "").replace("(disco)", "")

    def read_log(self):
        """The log comes a little later than what it tells about."""
        if self.log_file is None:
            return
        new = self.log_file.read()
        self.log += new
        errors = [row for row in new.splitlines() if "[ERROR]" in row]
        require(all(any(text in row for text in self.allowed) for row in errors), f"{errors[:5]}")

    def close(self, check=True):
        """The end, with a last look at the log."""
        if self.process:
            process, self.process = self.process, None
            if check:
                process.stdin.write(b"quit\n")
                process.stdin.close()
            else:
                process.kill()
            process.stdout.read()
            process.wait()
            if check:
                self.read_log()
                require("Setting initial values" in self.log, "This is not the log of the board")

    def value(self, line):
        """The number that the monitor gives."""
        return int(re.findall(r"^\s*(0x[0-9a-fA-F]+|\d+)\s*$", self.command(line), re.M)[-1], 0)

    def look(self):
        path = self.directory / "now.ppm"
        path.unlink(missing_ok=True)
        self.command(f"sysbus.dsi SavePicture @{path}")
        self.page = Page(path) if path.exists() else Page(None)
        return self.page

    def keep(self, name):
        """Keeps the picture of the panel for people."""
        self.saved += 1
        path = self.directory / f"{self.saved:02}-{name}.png"
        subprocess.run(["magick", self.directory / "now.ppm", "-rotate", "90", path], check=True)
        return path

    # ---- Fingers ----

    def down(self, x, y):
        self.command(f"sysbus.i2c1.touch MovePortrait {x} {y}")
        self.command("sysbus.i2c1.touch Press")

    def move_to(self, x, y):
        self.command(f"sysbus.i2c1.touch MovePortrait {x} {y}")

    def up(self):
        self.command("sysbus.i2c1.touch Release")

    def tap(self, label, wait=None, hold=0.05):
        """Touches these letters. Then it waits for a page with the text `wait`."""
        self.down(*self.page.find(label).middle)
        self.run_for(hold)
        self.up()
        if wait is None:
            self.settle()
        else:
            self.until(wait)

    def settle(self):
        """Until the finger is known to be lifted and the panel shows a new frame."""
        self.run_for(0.32)
        self.look()

    def until(self, text, limit=60, step=0.4):
        """Until one line of the page is this text."""
        waited = 0
        while True:
            self.run_for(step)
            waited += step
            if text in self.look().text:
                # The rest of the page may have come after the picture was made.
                self.run_for(0.25)
                self.look()
                return waited
            require(waited < limit, f"{text!r} did not come: {self.page.text}")

    def finish(self):
        """Until the program has done its work, and the page stands still."""
        while True:
            before = self.page
            self.run_for(0.25)
            if self.look().rows == before.rows and self.page.text and "One moment" not in self.page.text:
                return

    # ---- What users do ----

    def start(self):
        """From the power to the first page. The panel has no picture before."""
        self.run_for(1.2)
        self.until("Oxivault signer")

    def type_word(self, word):
        for i, letter in enumerate(word):
            big = [line for line in self.page.lines if line.text == word and line.y < 300]
            if i and big:
                return self.tap_line(big[-1])
            self.tap(letter)
        self.tap_line(self.only(word, 110))

    def only(self, text, below):
        """The first line with this text below this row."""
        lines = [line for line in self.page.lines if line.text == text and line.y > below]
        require(lines, f"No {text!r} to touch: {self.page.text}")
        return lines[0]

    def tap_line(self, line):
        self.down(*line.middle)
        self.run_for(0.05)
        self.up()
        self.settle()

    def type_text(self, text):
        layer = "abc"
        for letter in text:
            if letter == " ":
                self.tap("Space")
                continue
            if letter not in LAYERS[layer]:
                layer = next(name for name, signs in LAYERS.items() if letter in signs)
                self.tap(layer)
            self.tap_line(self.only(letter, 270))

    def unlock(self, words=WORDS, passphrase=PASSPHRASE, fingerprint=FINGERPRINT):
        self.start()
        self.tap("Go on", "Type the words")
        self.tap("Type the words", "Word 1")
        for word in words:
            self.type_word(word)
        self.tap("That was the last", "Passphrase")
        self.type_text(passphrase)
        self.tap("Go on", f"Wallet {fingerprint}")

    def read_through(self):
        """Every page of a review, to the last one. Gives the texts of each."""
        pages = []
        while True:
            # A file with many fields makes the pages slow: the page before may still be there, with its button.
            # The last button of the new page comes last.
            for _ in range(10):
                text = self.page.text
                found = re.search(r"Page (\d+) of (\d+)", " ".join(text))
                if found and int(found[1]) == len(pages) + 1 and {"Next", "Sign"} & set(text):
                    break
                self.settle()
            pages.append(text)
            require(found, f"This is no page of a review: {text}")
            number, count = map(int, found.groups())
            require(number == len(pages), f"Page {number} after {len(pages) - 1}")
            if number == count:
                return pages
            self.tap("Next")

    def open(self, name):
        """From the wallet's page to the first one behind the choice of this file."""
        self.tap("Sign a file", "Which file?")
        while name not in self.page.text:
            self.tap("Down")
        self.tap(name)
        self.finish()

    def said(self, title):
        """The text of a page that says something, as one line."""
        require(self.page.text[0] == title and self.page.text[-1] == "Go on", f"{self.page.text}, not {title}")
        return " ".join(self.page.text[1:-1])

    # ---- Memory ----

    def dump(self, name):
        sizes = {"sram": 0x50000, "ccm": 0x10000, "sdram": 0x1000000, "flash": 0x200000, "backup": 0x1000}
        path = self.directory / f"{name}.dump"
        self.command(f"sysbus.{name} DumpBinary @{path} 0 {sizes[name]}")
        content = path.read_bytes()
        path.unlink()
        return content

    def stack_used(self):
        """The bytes from the lowest place that was ever written to the top."""
        return len(self.dump("ccm").lstrip(b"\0"))

    def files(self):
        return card_files(self.card_image)


def make_card(path, files):
    """A new card with these files, by their names."""
    with path.open("wb") as file:
        file.truncate(CARD_SIZE)
    subprocess.run(["mkfs.fat", "-F", "16", "-i", "80A04690", path], check=True, stdout=subprocess.DEVNULL)
    for name, content in files.items():
        subprocess.run(["mcopy", "-i", path, "-", f"::{name}"], check=True, input=content)


def card_files(path):
    names = subprocess.run(["mdir", "-b", "-i", path, "::"], check=True, capture_output=True, text=True).stdout
    names = [line.removeprefix("::/") for line in names.splitlines()]
    return {name: subprocess.run(["mtype", "-i", path, f"::{name}"], check=True, capture_output=True).stdout
            for name in names if name}


def command_line(tool, file, words=WORDS, passphrase=PASSPHRASE):
    """The pages and the signed file of the command-line signer, which has the same core."""
    signed = file.with_name(file.stem + ".cli")
    signed.unlink(missing_ok=True)
    count, text = 0, None
    # An empty line goes on. The word comes at the last page, whose number the first try tells.
    for _ in range(2):
        lines = [" ".join(words), passphrase, *[""] * max(count - 1, 0), "yes"]
        done = subprocess.run([tool, "sign", file, signed], input="\n".join(lines) + "\n", capture_output=True,
                              text=True)
        text = done.stdout
        if done.returncode == 0 or count:
            break
        found = re.search(r"1 of (\d+)", text)
        count = int(found[1]) if found else 0
    return text, signed.read_bytes() if signed.exists() else None, done.stderr
