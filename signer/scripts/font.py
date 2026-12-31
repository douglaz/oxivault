"""font.py BDF OUT: the glyphs of printable ASCII from a BDF font, as the screen crate wants them.

Two bytes for each row of pixels, the leftmost pixel in the highest bit, one glyph after the other. The
files in screen/font were made with this from Spleen 2.3.0 (https://github.com/fcambus/spleen, the
release archive with the SHA-256 7b5729aaa8378e9987eccdb98c644180a875dcc22ee7258d8be3791238b87a02):
title.bin from spleen-12x24.bdf, body.bin from spleen-16x32.bdf and small.bin from spleen-5x8.bdf.

font.py --oled writes oled.bin and the four-column title font oled-title.bin.
font.py --check-oled checks those same bytes and the distance between letters, there and on the Maix Cube,
which shows title.bin with 11 columns from one letter to the next.
"""

from itertools import combinations
from pathlib import Path
import sys


def oled(check):
    folder = Path(__file__).resolve().parents[1] / "screen/font"
    source = (folder / "oled.txt").read_text().splitlines()
    rows = [tuple(int(row, 16) for row in line.split()) for line in source if not line.startswith("#")]
    assert len(rows) == 95
    assert all(len(glyph) == 7 and all(0 <= row < 32 for row in glyph) for glyph in rows)
    data = bytes(byte for glyph in rows for row in glyph for byte in (row << 3, 0))
    path = folder / "oled.bin"
    small = (folder / "small.bin").read_bytes()
    # The four-column titles keep the ink of the last column by joining it
    # to its neighbour. Only six Spleen glyphs use that extra column.
    narrow = bytes((byte & 0xf0) | ((byte & 0x08) << 1) for byte in small)
    title_path = folder / "oled-title.bin"
    if not check:
        path.write_bytes(data)
        title_path.write_bytes(narrow)
        return
    assert path.read_bytes() == data, "regenerate oled.bin with font.py --oled"
    assert title_path.read_bytes() == narrow, "regenerate oled-title.bin with font.py --oled"

    apart(lambda code: sum(row << (5 * y) for y, row in enumerate(rows[code - 32])), 35)
    title = (folder / "title.bin").read_bytes()
    row = lambda code, y: int.from_bytes(title[2 * (24 * (code - 32) + y):][:2], "big") >> 5
    apart(lambda code: sum(row(code, y) << (11 * y) for y in range(24)), 11 * 24)


def apart(dots, count):
    """No letter looks like another one, even if one of its dots is wrong."""
    # This superset includes both address alphabets, their prefixes, Base58 and hex.
    letters = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
    glyphs = [dots(ord(c)) for c in letters]
    for (a, x), (b, y) in combinations(zip(letters, glyphs), 2):
        assert (x ^ y).bit_count() >= 4, f"{a} and {b} differ in fewer than four dots"
    for letter, glyph in zip(letters, glyphs):
        for bit in range(count):
            changed = glyph ^ (1 << bit)
            candidates = [candidate for candidate in glyphs if (candidate ^ changed).bit_count() <= 1]
            assert candidates == [glyph], f"{letter} is ambiguous with dot {bit} flipped"


if sys.argv[1:] in (["--oled"], ["--check-oled"]):
    oled(sys.argv[1] == "--check-oled")
    sys.exit()

glyphs, code, rows = {}, None, None
for line in open(sys.argv[1]):
    word, *rest = line.split() or [""]
    if word == "FONTBOUNDINGBOX":
        box = rest
    elif word == "ENCODING":
        code = int(rest[0])
    elif word == "BBX":
        assert rest == box, code
    elif word == "BITMAP":
        rows = []
    elif word == "ENDCHAR":
        glyphs[code], rows = rows, None
    elif rows is not None:
        rows.append(bytes.fromhex(word).ljust(2, b"\0"))
with open(sys.argv[2], "wb") as out:
    for code in range(0x20, 0x7f):
        assert len(glyphs[code]) == int(box[1])
        out.write(b"".join(glyphs[code]))
