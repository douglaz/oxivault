"""What is secret about a wallet, and how the reference implementation of BBQr splits and joins a file. Nothing
here comes from the signer."""
import hashlib
import hmac
import os
from pathlib import Path
import re
import subprocess
import sys
import types

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def add(a, b):
    if a is None or b is None:
        return a or b
    if a[0] == b[0]:
        if (a[1] + b[1]) % P == 0:
            return None
        slope = 3 * a[0] ** 2 * pow(2 * a[1], -1, P)
    else:
        slope = (b[1] - a[1]) * pow(b[0] - a[0], -1, P)
    x = (slope * slope - a[0] - b[0]) % P
    return x, (slope * (a[0] - x) - a[1]) % P


def public(secret):
    point, step = None, G
    while secret:
        if secret & 1:
            point = add(point, step)
        step, secret = add(step, step), secret >> 1
    return bytes([2 + point[1] % 2]) + point[0].to_bytes(32, "big")


def keys(words, passphrase, paths=("84h/1h/0h/0/3", "84h/1h/0h/1/1", "84h/1h/0h/1/4")):
    """The fingerprint, the seed, and the private keys and chain codes on these paths (BIP-32, BIP-39)."""
    seed = hashlib.pbkdf2_hmac("sha512", " ".join(words).encode(), b"mnemonic" + passphrase.encode(), 2048)
    split = lambda key, data: (lambda d: (d[:32], d[32:]))(hmac.digest(key, data, "sha512"))
    master = split(b"Bitcoin seed", seed)
    known = {(): master}
    for path in paths:
        steps = path.split("/")
        for depth in range(len(steps)):
            before, step = tuple(steps[:depth]), steps[depth]
            secret, chain = known[before]
            number = int(step.rstrip("h")) + (step.endswith("h") << 31)
            start = b"\0" + secret if step.endswith("h") else public(int.from_bytes(secret, "big"))
            tweak, new = split(chain, start + number.to_bytes(4, "big"))
            child = (int.from_bytes(tweak, "big") + int.from_bytes(secret, "big")) % N
            known[(*before, step)] = child.to_bytes(32, "big"), new
    sha = hashlib.sha256(public(int.from_bytes(master[0], "big"))).digest()
    return hashlib.new("ripemd160", sha).digest()[:4].hex(), seed, list(known.values())


def taproot_secrets(secret):
    """The tweak and tweaked scalar for a BIP-86 internal key."""
    scalar = int.from_bytes(secret, "big")
    point = public(scalar)
    tag = hashlib.sha256(b"TapTweak").digest()
    tweak = hashlib.sha256(tag + tag + point[1:]).digest()
    even = scalar if point[0] == 2 else N - scalar
    return tweak, ((even + int.from_bytes(tweak, "big")) % N).to_bytes(32, "big")


class Pieces:
    """Any eight bytes of some values, as they are, back to front, and in words of 4 or 8 bytes."""

    def __init__(self):
        self.parts = {}

    def add(self, what, value, number=True):
        turned = lambda size: b"".join(value[i:i + size][::-1] for i in range(0, len(value), size))
        for form in [value, *([turned(4), turned(8), value[::-1]] if number else [])]:
            for i in range(len(form) - 7):
                self.parts[form[i:i + 8]] = what

    def find(self, memory):
        """How many parts of each kind are there."""
        # Most of the outer memory has nothing at all, and that has no secret in it.
        full = [memory[i:i + 4096] for i in range(0, len(memory), 4096)]
        empty = [len(set(page)) == 1 for page in full]
        beside = lambda i: all(empty[max(i - 1, 0):i + 2])
        memory = b"".join(b"" if beside(i) else page for i, page in enumerate(full))
        found = {}
        for part, what in self.parts.items():
            if part in memory:
                found[what] = found.get(what, 0) + 1
        return found


class Secrets(Pieces):
    """What nobody may see of a wallet."""

    def __init__(self, words, passphrase, receiving=()):
        super().__init__()
        self.parts[passphrase.encode()] = "the passphrase"
        self.add("the words", " ".join(words).encode(), False)
        self.add("the letters", "".join(words).encode(), False)
        paths = ("84h/1h/0h/0/3", "84h/1h/0h/1/1", "84h/1h/0h/1/4",
                 "86h/1h/0h/0/0", "86h/1h/0h/1/4")
        _, seed, pairs = keys(words, passphrase, paths)
        self.add("the seed", seed)
        for i, (secret, chain) in enumerate(pairs):
            self.add("a child private key" if i else "a private key", secret)
            self.add("a child chain code" if i else "a chain code", chain)
        if receiving:
            for secret, chain in keys(words, passphrase, receiving)[2][1:]:
                self.add("a receiving private key", secret)
                self.add("a receiving chain code", chain)
        # BIP-341, Computing the output script. Check each endpoint independently.
        for path in (p for p in (*paths, *receiving) if p.startswith("86h/")):
            secret = keys(words, passphrase, [path])[2][-1][0]
            tweak, tweaked = taproot_secrets(secret)
            self.add("a Taproot tweak", tweak)
            self.add("a tweaked key", tweaked)


class SharedList(Pieces):
    """The keys of all signers in a descriptor, as text and as the numbers in it (BIP-32), and an address."""

    def __init__(self, descriptor, address):
        super().__init__()
        self.add("an address", address.encode(), False)
        for number, key in enumerate(re.findall(rb"tpub\w+", descriptor), 1):
            value = 0
            for letter in key:
                value = value * 58 + b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".index(letter)
            body = value.to_bytes(82, "big")
            self.add(f"the text of key {number}", key, False)
            self.add(f"the chain code of key {number}", body[13:45])
            self.add(f"the point of key {number}", body[46:78])


# The reference asks this library for one table only: how many letters a version of the QR code holds.
CAPACITY = {version: {"L": {2: 0}} for version in range(1, 41)}


def reference():
    sys.modules["pyqrcode"] = types.SimpleNamespace(tables=types.SimpleNamespace(data_capacity=CAPACITY))
    sys.path.insert(0, os.environ["BBQR"])
    import bbqr
    sys.path.pop(0)
    return bbqr


def split(file, encoding, letters):
    CAPACITY[20]["L"][2] = letters
    return reference().split_qrs(file, "P", encoding, min_version=20, max_version=20)[1]


def join(texts):
    kind, file = reference().join_qrs(texts)
    assert kind == "P", kind
    return file


# What a person holds before the camera: a code of seed words on paper (the format SeedQR), here of the test words.
INDICES = [1019, 2015, 1790, 2039, 1983, 1533, 2031, 1919, 1019, 2015, 1790, 2040]
STANDARD = "".join(f"{i:04}" for i in INDICES)
PART = re.compile(r"Hide this: ([A-F])([1-6]), (\d+) of (\d+)")


def code_secrets(secret, words, parts=()):
    """What a code of these words leaves beside the words themselves. `parts` are those of the code on the display."""
    listed = (Path(__file__).resolve().parents[2] / "core/src/tests/english.txt").read_text().split()
    numbers = [listed.index(word) for word in words]
    secret.add("the digits", "".join(f"{number:04}" for number in numbers).encode(), False)
    entropy = int("".join(f"{number:011b}" for number in numbers), 2) >> len(words) // 3
    secret.add("the entropy", entropy.to_bytes(len(words) * 4 // 3, "big"))
    if parts:
        # The painter has a bit for each square, the first one in the lowest place.
        squares = together(parts)
        bits = "".join("01"[squares[place] == "#"] for place in sorted(squares))
        dots = bytes(int(bits[i:i + 8][::-1], 2) for i in range(0, len(bits), 8))
        # The corners of every code of this size are the same.
        across = round(len(squares) ** 0.5)
        secret.add("the squares", dots[across:-across], False)
    return secret


def together(parts):
    """The squares of a code from its parts, as they were read from the display: each has its title, and its rows of
    squares with `#` for a black one."""
    squares = {}
    for title, rows in parts:
        letter, column, number, count = PART.fullmatch(title).groups()
        across = round(int(count) ** 0.5)
        down, right = ord(letter) - ord("A"), int(column) - 1
        assert int(number) == down * across + right + 1, title
        squares |= {(5 * down + y, 5 * right + x): square for y, row in enumerate(rows) for x, square in enumerate(row)}
    side = max(squares)[0] + 1
    assert side in (25, 29) and len(squares) == side * side, f"{len(squares)} squares in {side} rows"
    return squares


def paper(parts, path, pixels=8):
    """The picture of the paper on which somebody has drawn these parts."""
    squares = together(parts)
    white = max(squares)[0] + 9
    dots = b"".join(bytes(0 if squares.get((y - 4, x - 4)) == "#" else 255 for x in range(white) for _ in range(pixels))
                    * pixels for y in range(white))
    path.write_bytes(b"P5\n%d %d\n255\n" % (white * pixels, white * pixels) + dots)
    return path


def read_code(picture):
    """The text of the one QR code in a picture, by ZBar."""
    done = subprocess.run(["zbarimg", "--quiet", "--raw", "-Sdisable", "-Sqrcode.enable", picture],
                          capture_output=True, text=True)
    assert done.returncode == 0, f"{picture}: no code"
    return done.stdout.strip()
