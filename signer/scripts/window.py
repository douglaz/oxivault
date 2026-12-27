"""window.py SIMULATOR: the simulator's window, on a display that nobody sees.

Types the words and saves an account, faster than anybody can. What the window shows is compared with what the
same keys give without a window.
"""

import os, pathlib, subprocess, sys, tempfile, time

from screen import Display

SIMULATOR = sys.argv[1]
# From the test vectors of BIP-39. Everybody knows these words.
WORDS = "legal winner thank year wave sausage worth useful legal winner thank yellow".split()


def pixels(display, file, *options):
    return display.run("magick", str(file), *options, "-depth", "8", "RGB:-")


with tempfile.TemporaryDirectory(prefix="window.") as folder:
    folder = pathlib.Path(folder)
    (folder / "card").mkdir()
    # The words, no passphrase, the account 0 to the card, and the account's file name on the screen.
    steps = ["enter", "enter", *[step for word in WORDS for step in (f"type {word}", "enter")], "enter",
             "enter", "down", "down", "enter", "enter", "enter", "enter"]
    (folder / "script").write_text("\n".join(steps) + "\n")
    subprocess.run([SIMULATOR, folder / "card", folder / "script", folder / "frames"], check=True,
                   stdout=subprocess.DEVNULL)
    [exported] = (folder / "card").iterdir()
    text = exported.read_bytes()
    exported.unlink()
    last = sorted((folder / "frames").iterdir())[-1]

    display = Display(800, 600)
    try:
        env = display.env | {"LD_LIBRARY_PATH": os.environ["WINDOW_LIBS"]}
        program = subprocess.Popen([SIMULATOR, folder / "card"], env=env)
        window = display.find("Oxivault signer")
        display.tool("windowfocus", "--sync", window)
        for step in steps:
            word, _, rest = step.partition(" ")
            if word == "type":
                display.tool("type", "--delay", 0, rest)
            else:
                display.tool("key", "--delay", 0, {"enter": "Return", "down": "Down"}[word])
        end = time.time() + 20
        while not exported.exists() and time.time() < end:
            time.sleep(0.1)
        time.sleep(0.5)
        display.picture(folder / "window.png", window)
        if not exported.exists():
            display.picture("window-failed.png", window)
        assert exported.read_bytes() == text
        assert pixels(display, folder / "window.png") == pixels(display, last, "-scale", "200%")
        print("the window takes the keys and shows the same picture as a script")
        # Without a window manager nobody can ask a window to close.
        program.terminate()
        program.wait(20)
    finally:
        display.close()
