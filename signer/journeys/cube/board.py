"""The emulated Cube under the hands of a user: Renode runs while the journey looks at the panel and presses."""
import re
import subprocess

import boot
from device import card_files, put_files
from hands import Hands
from journey import require
from monitor import Monitor
from page import Page
from verify import CARD_SIZE, empty_card

PADS = {"enter": 10, "next": 16, "previous": 11}
MEMORY = {"sram": 0x600000, "aisram": 0x200000, "past": 0x800000}


class Cube(Monitor, Hands):
    sign, allowed = "cube: Machine started.", ["LCD has no visible frame"]
    OFF = "The power chip has switched off"

    def __init__(self, directory, image, files=None, measure=False):
        self.directory, self.image, self.card = directory, image, None
        # The panel keeps its state over a restart, so every start finds it in the middle of a command.
        flash = boot.trial_flash(image.read_bytes())
        self.commands = [*boot.commands(flash, directory, platform="apart.repl"), "cube_half_command"]
        self.commands.append("cube_check_card_writes")
        if measure:
            self.commands.append(f"cube_measure_stack {self.address('wipe_stack')}")
        self.start_renode()
        if files is not None:
            self.insert_card(files)
        self.settle(0.6)

    # ---- Eyes and fingers ----

    def picture(self):
        """None if the display is dark."""
        path = self.directory / "now.ppm"
        path.unlink(missing_ok=True)
        self.command(f"cube_save_picture @{path}")
        return path.read_bytes() if path.exists() else None

    def settle(self, seconds=0.06, limit=60):
        """Until the page stands still, and is not the one of a work that goes on."""
        self.run_for(seconds)
        before, waited = self.picture(), 0
        while True:
            self.run_for(0.03)
            now = self.picture()
            if now == before:
                self.page = now and Page.of_panel(now)
                if now and self.page.title != "One moment" or self.OFF in self.log:
                    return
            before, waited = now, waited + 0.03
            require(waited < limit, f"This page does not go away: {self.page}")

    def title(self):
        """That of a page that is there already, while the rest is still drawn. The picture may be in the middle
        of it."""
        try:
            return Page.of_panel(self.picture()).title
        except (AssertionError, KeyError, AttributeError):
            return None

    def run_for(self, seconds):
        self.command(f'emulation RunFor "{seconds}"')

    def speed(self, mips=100, step=0.0001):
        """Millions of instructions in a second, and seconds between two looks at the other parts."""
        self.command(f"sysbus.hart0 PerformanceInMips {mips}")
        self.command(f'emulation SetGlobalQuantum "{step}"')

    def hold(self, button, down=True):
        self.command(f"sysbus.gpiohs Button {PADS[button]} {str(down).lower()}")

    def press(self, button, times=1):
        self.presses += times
        for _ in range(times):
            self.hold(button)
            self.run_for(0.045)
            self.hold(button, False)
            self.run_for(0.045)
        self.settle()

    def rest(self, seconds):
        """Nobody presses anything. The program only looks at its clock then, for which few instructions and long
        steps of the time are enough."""
        self.speed(10, 0.005)
        self.run_for(seconds)
        self.speed()
        self.settle()

    # ---- The card ----

    def insert_card(self, files, name="card"):
        image = self.directory / f"{name}.img"
        self.card = empty_card(image)
        put_files(self.card, files)
        self.command(f"cube_insert_card @{image} {CARD_SIZE}")

    def remove_card(self):
        self.command("cube_remove_card")

    def files(self):
        return card_files(self.card)

    # ---- The chip ----

    def dump(self, name):
        path = self.directory / f"{name}.dump"
        self.command(f"sysbus.{name} DumpBinary @{path} 0 {MEMORY[name]}")
        content = path.read_bytes()
        path.unlink()
        return content

    def memory(self):
        """The general memory, through the cache and past it."""
        return self.dump("sram") + self.dump("past")

    def address(self, name):
        """Where this function is."""
        symbols = subprocess.check_output(["nm", "--demangle", self.image.with_suffix(".elf")], text=True)
        [at] = re.findall(rf"^(\w+) [tT] \S*\b{name}\b", symbols, re.M)
        return int(at, 16)

    def close(self, check=True):
        if self.process:
            super().close(check)
            if check:
                strange = re.findall(r".*non existing peripheral.*", self.log)
                require(not strange, f"There is nothing at this address: {strange[:3]}")
                require(not (self.directory / "serial.log").stat().st_size, "It wrote to the serial console")
