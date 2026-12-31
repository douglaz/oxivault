"""codes.py DRIVER SIMULATOR: QR codes against the reference implementation of BBQr and another reader.

First random files, split by one side and joined by the other. Then the whole way: codes of the
reference go into the simulator, and what it shows is read from the saved pictures with ZBar. So are
the addresses on the small display of the Mk4.
"""

import os, pathlib, random, subprocess, sys, tempfile, types
from concurrent.futures import ThreadPoolExecutor

DRIVER, SIMULATOR = sys.argv[1:]
FILES = 2000
# The signer takes 262144 bytes, but counts the last part as if it were as large as the others.
LARGEST = 262_144 - 2685
# From the test vectors of BIP-39, like the passphrase TREZOR. Everybody knows these words.
WORDS = "legal winner thank year wave sausage worth useful legal winner thank yellow".split()
# On the Mk4's keys: the steps down to a word that shares its digits, and the way to each letter of TREZOR.
MK4_CHOICE = {"year": ["type 888"], "wave": ["type 8"]}
MK4_TREZOR = ["29999888", "55", "29", "999998", "77555", "888"]

# The reference asks this library for one table only: how many letters a version of the QR code holds.
# Here it gets a number of our choice, which gives more ways to split a file.
capacity = {version: {"L": {2: 0}} for version in range(1, 41)}
sys.modules["pyqrcode"] = types.SimpleNamespace(tables=types.SimpleNamespace(data_capacity=capacity))
sys.path.insert(0, os.environ["BBQR"])
from bbqr import join_qrs, split_qrs

driver = subprocess.Popen([DRIVER], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)


def ask(*question):
    driver.stdin.write(" ".join(map(str, question)) + "\n")
    driver.stdin.flush()
    word, _, rest = driver.stdout.readline().strip().partition(" ")
    return word, rest


def reference(file, encoding, letters):
    capacity[20]["L"][2] = letters
    _, texts = split_qrs(file, "P", encoding, min_version=20, max_version=20)
    # Without gain the reference does not compress, whatever it is asked for.
    return texts[0][2], texts


def compare(seed):
    rng = random.Random(seed)
    print(f"seed {seed}")
    seen = {"H": 0, "2": 0, "Z": 0}
    codes = refused = largest = 0
    for round in range(FILES):
        # Some of the largest that the signer takes, and random bytes as well as repeated ones.
        size = LARGEST if round < 4 else int(2 ** rng.uniform(0, 16))
        some = rng.randbytes(rng.choice([1, 7, 100, size, size, size]))
        file = (some * (size // len(some) + 1))[:size]
        largest = max(largest, size)
        # So that there are at most 1295 parts, and no part is too large for a code.
        fewest = size * 2 // 1200 + 40
        letters = int(fewest * (4296 / fewest) ** rng.random())
        for encoding in "H2Z":
            encoding, texts = reference(file, encoding, letters)
            seen[encoding] += 1
            codes += len(texts)
            mixed = texts + rng.choices(texts, k=3)
            rng.shuffle(mixed)
            assert ask("join", *mixed) == ("file", file.hex()), (seed, round, encoding)
            if len(texts) > 1:
                left_out = rng.choice(texts)
                assert ask("join", *[t for t in texts if t != left_out]) == ("missing", "1")
                # A part of a file that is split in another way.
                _, others = reference(file + b"more" * letters, encoding, letters)
                if others[0][:6] != texts[0][:6]:
                    wrong = texts[:-1] + others[-1:]
                    assert ask("join", *wrong)[0] == "refused"
                    refused += 1
        letters = rng.randint(size * 2 // 1200 + 16, 4296)
        texts = " ".join(ask("split", letters, file.hex())).split()
        assert max(map(len, texts)) <= letters
        rng.shuffle(texts)
        assert join_qrs(texts) == ("P", file), (seed, round)
    assert min(seen.values()) > FILES // 5 and refused > FILES // 3, (seen, refused)
    print(f"reference to signer: {seen} files in {codes} codes, the largest with {largest} bytes, "
          f"and {refused} mixed series refused; signer to reference: {FILES} files")


def read(picture):
    done = subprocess.run(["zbarimg", "--quiet", "--raw", "-Sdisable", "-Sqrcode.enable",
                           str(picture)], capture_output=True, text=True, check=True)
    return done.stdout.strip()


def pictures(folder):
    """Signs a file from the codes of the reference, and reads the signed one from the pictures."""
    (folder / "samples").mkdir()
    assert ask("samples", folder / "samples")[0] == "written"
    unlock = ["enter", "enter", *[step for word in WORDS for step in (f"type {word}", "enter")], "enter",
              "type TREZOR", "enter"]
    for name, encoding in [("small", "H"), ("small", "2"), ("small", "Z"), ("large", "Z")]:
        here = folder / f"{name}-{encoding}"
        (here / "card").mkdir(parents=True)
        file = (folder / "samples" / f"{name}.psbt").read_bytes()
        used, texts = reference(file, encoding, 2000)
        assert used == encoding
        texts.reverse()
        (here / "card/codes").write_text("\n".join(texts))
        steps = [*unlock, "down", "enter", "scan codes", "enter 3", "type y",
                 # To the card, and as codes: the whole series once.
                 "enter", "enter", "down", "enter", "tick 40"]
        if name == "small":
            # And the account.
            steps += ["enter", "down 2", "enter", "down 2", "enter", *(["down"] if encoding == "2" else []), "enter 4",
                      "down", "enter", "shot account"]
        (here / "script").write_text("\n".join(steps) + "\n")
        done = subprocess.run([SIMULATOR, here / "card", here / "script", here / "frames"],
                              check=True, capture_output=True, text=True).stdout
        shown = [line[:4] for line in done.splitlines() if "(QR code)" in line]
        with ThreadPoolExecutor(4) as pool:
            texts = list(pool.map(lambda n: read(here / "frames" / f"{n}.png"), shown))
        # The account's code is among them, and several pictures hold the same code.
        signed = [text for text in texts if text.startswith("B$")]
        saved = (here / "card/scanned-signed.psbt").read_bytes()
        assert join_qrs(signed) == ("P", saved)
        print(f"pictures: {name} file of {len(file)} bytes in encoding {encoding}, signed file of "
              f"{len(saved)} bytes read from {len(set(signed))} codes of {len(signed[0])} letters")
        if name == "small":
            # This is one code with the plain text.
            [account] = (here / "card").glob("*.txt")
            assert read(here / "frames/account.png") == account.read_text()
            assert account.read_text().startswith("tr(" if encoding == "2" else "wpkh(")


def mk4_addresses(folder):
    """The address of a key and that of a script have codes of their own sizes on the Mk4."""
    keys = "abc2 def3 ghi4 jkl5 mno6 pqrs7 tuv8 wxyz9".split()
    digits = str.maketrans({letter: group[-1] for group in keys for letter in group[:-1]})
    # The words fit the same keys as others do, and this many steps down is the right one.
    unlock = ["enter 2"]
    for word in WORDS:
        unlock += [f"type {word.translate(digits)}", "enter", *MK4_CHOICE.get(word, []), "enter"]
    unlock += ["type 0", *[s for presses in MK4_TREZOR for s in (f"type {presses}", "enter")], "type 0", "enter"]
    (folder / "empty").mkdir()
    for name, length in [("tb1q", 42), ("tb1p", 62)]:
        script = folder / f"{name}.txt"
        script.write_text("\n".join([*unlock, "down 2", "enter", *["down"] * (name == "tb1p"), "enter", "type 1",
                                     "enter", "shot text", "enter", "shot code"]) + "\n")
        shown = subprocess.run([SIMULATOR, "--mk4", folder / "empty", script, folder / name],
                               check=True, capture_output=True, text=True).stdout
        [page] = [line for line in shown.splitlines() if " Address 0 | " in line]
        address = "".join(page.split(" | ")[1].split(" / ")[:4]).replace(" ", "")
        assert address.startswith(name) and len(address) == length, page
        assert read(folder / name / "code.png").lower() == address
        print(f"pictures: the Mk4's code with {address}")


compare(int.from_bytes(os.urandom(4)))
with tempfile.TemporaryDirectory(prefix="codes.") as folder:
    pictures(pathlib.Path(folder))
    mk4_addresses(pathlib.Path(folder))
driver.stdin.close()
assert driver.wait(20) == 0
