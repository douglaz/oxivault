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
    # Draws what the camera sees: ../../sight/examples/pictures.rs.
    pictures = None

    def __init__(self, directory, image, files=None, measure=False):
        self.directory, self.image, self.card = directory, image, None
        # The panel keeps its state over a restart, so every start finds it in the middle of a command.
        flash = boot.trial_flash(image.read_bytes())
        self.commands = [*boot.commands(flash, directory, platform="apart.repl"), "cube_half_command"]
        self.commands.append("cube_check_card_writes")
        if measure:
            self.commands.append(f"cube_measure_stack {self.symbol('wipe_stack')}")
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

    # ---- The camera ----

    def show(self, text, turned=0, tilted=0, blur=0.6):
        """Holds a code before the camera."""
        picture = self.directory / "camera.rgb"
        text = text if isinstance(text, bytes) else text.encode()
        subprocess.run([self.pictures, "show", picture, *map(str, (turned, tilted, blur))], input=text, check=True)
        self.command(f"sysbus.dvp LoadRgb @{picture} 640 480")

    def camera(self):
        """Whether it is on, how many pictures it took, and how much of them came while the panel was drawn."""
        said = self.command("sysbus.dvp Status")
        on, pictures, crossed = re.search(r"Camera (on|off), (\d+) pictures, (\d+) words", said).groups()
        return on == "on", int(pictures), int(crossed)

    def see(self, texts, limit=10, **look):
        """Each stays for three pictures, and then there is only paper. The camera may be in the middle of the first
        one, and the reader has two ways to look at one."""
        for text in texts:
            if text is not None:
                self.show(text, **look)
            on, before, _ = self.camera()
            waited, pictures = 0, before
            while on and pictures < before + 3:
                self.run_for(0.05)
                waited += 0.05
                require(waited < limit, "The camera takes no pictures")
                on, pictures, _ = self.camera()
        paper = self.directory / "paper.rgb"
        paper.write_bytes(bytes([220]) * (640 * 480 * 3))
        self.command(f"sysbus.dvp LoadRgb @{paper} 640 480")
        self.settle()

    def see_paper(self, picture):
        """The drawing itself, in the middle of the camera's picture."""
        _, shape, _, dots = picture.read_bytes().split(b"\n", 3)
        side = int(shape.split()[0])
        beside, above = (640 - side) // 2, (480 - side) // 2
        rows = [bytes([220]) * 640] * above
        rows += [bytes([220]) * beside + dots[y * side:][:side] + bytes([220]) * (640 - side - beside) for y in range(side)]
        rows += [bytes([220]) * 640] * (480 - side - above)
        camera = self.directory / "camera.rgb"
        camera.write_bytes(bytes(dot for row in rows for dot in row for _ in range(3)))
        self.command(f"sysbus.dvp LoadRgb @{camera} 640 480")
        self.see([None])

    def see_strange(self):
        self.see([""])

    def camera_answers(self, answers):
        self.command(f"sysbus.dvp SetAbsent {str(not answers).lower()}")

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

    def symbol(self, name):
        """Where this function or memory is."""
        symbols = subprocess.check_output(["nm", "--demangle", self.image.with_suffix(".elf")], text=True)
        [at] = re.findall(rf"^(\w+) \w \S*\b{name}\b", symbols, re.M)
        return int(at, 16)

    def close(self, check=True):
        if self.process:
            if check:
                on, _, crossed = self.camera()
                require(not on, "The camera is still on")
                require(not crossed, f"The panel got {crossed} words during a picture")
            super().close(check)
            if check:
                strange = re.findall(r".*non existing peripheral.*", self.log)
                require(not strange, f"There is nothing at this address: {strange[:3]}")
                require(not (self.directory / "serial.log").stat().st_size, "It wrote to the serial console")
