"""font.py BDF OUT: the glyphs of printable ASCII from a BDF font, as the screen crate wants them.

Two bytes for each row of pixels, the leftmost pixel in the highest bit, one glyph after the other. The
files in screen/font were made with this from Spleen 2.3.0 (https://github.com/fcambus/spleen, the
release archive with the SHA-256 7b5729aaa8378e9987eccdb98c644180a875dcc22ee7258d8be3791238b87a02):
title.bin from spleen-12x24.bdf and body.bin from spleen-16x32.bdf.
"""

import sys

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
        rows.append(int(word, 16).to_bytes(2, "big"))
with open(sys.argv[2], "wb") as out:
    for code in range(0x20, 0x7f):
        assert len(glyphs[code]) == int(box[1])
        out.write(b"".join(glyphs[code]))
