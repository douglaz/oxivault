"""Reads a picture of the Cube's display as a person does, with the two fonts and the places of the lines. It
paints the page again from what it has read: nothing on the glass is left unexplained."""
from functools import lru_cache
from pathlib import Path

FONTS = Path(__file__).resolve().parents[2] / "screen/font"
SIDE, TOP, ROW, ROWS, COLUMNS = 240, 26, 26, 6, 21
BLACK, WHITE, AMBER, GRAY = range(4)
# Where the camera's picture goes.
VIEW = 40, TOP, 160
# What the panel makes of the four colours in RGB565.
COLORS = {(0, 0, 0): BLACK, (255, 255, 255): WHITE, (255, 178, 0): AMBER, (180, 178, 180): GRAY}


class Font:
    def __init__(self, name, width, every, step):
        """`width` and the 24 or 32 rows of the file, of which each `every`th dot is shown."""
        raw = (FONTS / name).read_bytes()
        height = len(raw) // 190
        self.width, self.height, self.step, self.glyphs = width // every, height // every, step, {}
        for i in range(95):
            rows = [int.from_bytes(raw[2 * (i * height + y):][:2], "big") for y in range(0, height, every)]
            # Columns, with the uppermost dot in the lowest bit.
            self.glyphs[chr(32 + i)] = [sum((row >> 15 - x & 1) << y for y, row in enumerate(rows))
                                        for x in range(0, width, every)]

        edge = 15 if width == 16 else width
        self.glyphs["␣"] = [
            sum(1 << (y // every) for y in range(height // 2, height - 2, every)
                if 1 <= x < edge - 1 and (x <= 2 or x >= edge - 3 or y >= height - 4))
            for x in range(0, width, every)]

    def columns(self, text):
        line = [0] * SIDE
        for i, letter in enumerate(text):
            for x, bits in enumerate(self.glyphs[letter]):
                line[4 + i * self.step + x] |= bits
        return line

    @lru_cache(4096)
    def read(self, columns):
        """The one text with this ink, or nothing."""
        texts = [""]
        for i in range((SIDE - 4 - self.width) // self.step + 1):
            at = 4 + i * self.step
            fits = []
            for text in texts:
                before = self.glyphs[text[-1]] if text else [0] * self.width
                shared = [before[x + self.step] if x + self.step < self.width else 0 for x in range(self.step)]
                fits += [text + letter for letter, glyph in self.glyphs.items()
                         if all(glyph[x] | shared[x] == columns[at + x] for x in range(self.step))]
            texts = fits
        texts = {text.rstrip() for text in texts if self.columns(text) == list(columns)}
        assert len(texts) < 2, f"This may be any of {texts}"
        return texts.pop() if texts else None


LARGE, SMALL = Font("title.bin", 12, 1, 11), Font("body.bin", 16, 2, 8)


class Page:
    """`title`, `rows`, `note` and `enter` are the texts, `mark` the text on white ground."""

    def __init__(self, dots):
        """`dots` has a row of colours for each row of the display."""
        self.dots, self.mark, self.place = dots, None, None
        self.dark = not any(map(any, dots))
        self.code = not self.dark and set(dots[TOP]) == {WHITE} and set(dots[TOP + 1]) == {WHITE}
        self.view, self.part = None, None
        self.title, self.rows, self.note, self.enter, self.warns = "", [""] * ROWS, "", "", False
        if self.dark:
            return
        if set(dots[0]) == {WHITE}:
            # A code that takes the whole display, but for a line below it.
            self.code, self.note = True, (self._line(SMALL, 222, BLACK) or "").strip()
            return
        # Every line of a page begins with a row of dots that has only its ground.
        self.warns = dots[0][0] == AMBER
        self.title = self._line(LARGE, 1, BLACK)
        self.title = self._line(SMALL, 5, BLACK) if self.title is None else self.title
        assert self.title is not None, "No title"
        self.enter = self._line(LARGE, 214, AMBER)
        if self.title in ("Scan the QR codes", "Scan the words"):
            x, y, side = VIEW
            self.view = [row[x:x + side] for row in dots[y:y + side]]
            dots = [row[:x] + bytes(side) + row[x + side:] if y <= i < y + side else row for i, row in enumerate(dots)]
            self.dots = dots
        if self.title.startswith("Hide this: "):
            # Squares of 32 dots: black ones, and a dot in the middle of the others. A white line is around each.
            x, y, across, down = 39, TOP, *(next(n for n in (5, 4) if line[32 * n] == WHITE) for line in (
                dots[TOP][39:], [row[39] for row in dots[TOP:]]))
            self.part = ["".join("#" if dots[y + 32 * i + 2][x + 32 * j + 2] == BLACK else "." for j in range(across))
                         for i in range(down)]
            area = [[WHITE] * (32 * across + 1) for _ in range(32 * down + 1)]
            for i, row in enumerate(self.part):
                for j, square in enumerate(row):
                    first, side = (1, 31) if square == "#" else (15, 3)
                    for line in area[32 * i + first:][:side]:
                        line[32 * j + first:32 * j + first + side] = [BLACK] * side
            self.part_dots = dots[y + 2]
            for line, squares in zip(dots[y:], area):
                assert list(line[x:x + len(squares)]) == squares, f"Something else is on the part {self.title}"
            self.dots = dots = [row[:x] + bytes(len(area[0])) + row[x + len(area[0]):] if y <= i < y + len(area) else row
                                for i, row in enumerate(dots)]
        if not self.code:
            self.note = self._line(SMALL, 188, GRAY)
            for i in range(ROWS):
                self._row(i)
        assert None not in (self.enter, self.note, *self.rows), f"Not all is text: {self}"
        assert self.code or self.paint() == dots, f"There is more on the display than {self}"

    @classmethod
    @lru_cache(256)
    def of_frame(cls, frame):
        """From the 320 x 240 dots of the signer's own frame, two bits each."""
        rows = [frame[y * 80:y * 80 + 60] for y in range(SIDE)]
        return cls([bytes(byte >> shift & 3 for byte in row for shift in (6, 4, 2, 0)) for row in rows])

    @classmethod
    @lru_cache(256)
    def of_panel(cls, picture):
        magic, shape, depth, dots = picture.split(b"\n", 3)
        assert (magic, shape, depth) == (b"P6", b"240 240", b"255"), picture[:20]
        colors = iter(dots)
        # Only the camera's picture has other colours. Those are grey.
        colors = [COLORS.get(color, color[0]) for color in zip(colors, colors, colors)]
        return cls([bytes(colors[y * SIDE:(y + 1) * SIDE]) for y in range(SIDE)])

    def _line(self, font, y, color):
        return font.read(tuple(sum((self.dots[y + down][x] == color) << down for down in range(font.height))
                               for x in range(SIDE)))

    def _row(self, i):
        y = TOP + 2 + i * ROW
        marked = [x for x in range(SIDE) if self.dots[y][x] == WHITE]
        ink = [BLACK if dot == WHITE else WHITE for dot in self.dots[y]]
        self.rows[i] = LARGE.read(tuple(sum((self.dots[y + 1 + down][x] == ink[x]) << down for down in range(24))
                                        for x in range(SIDE)))
        if marked and self.rows[i] is not None:
            assert self.place is None, "Two marks"
            first, last = marked[0], marked[-1] + 1
            self.place = i, first, last - first
            column = max(first - 3, 0) // LARGE.step
            self.mark = self.rows[i] if last - first == SIDE else \
                self.rows[i][column:column + (last - first - 3) // LARGE.step].rstrip()

    def paint(self):
        dots = [bytearray([(AMBER if self.warns else GRAY) if y < TOP else BLACK]) * SIDE for y in range(SIDE)]
        if self.place:
            row, first, width = self.place
            for y in range(TOP + 2 + row * ROW, TOP + 2 + (row + 1) * ROW):
                dots[y][first:first + width] = bytes([WHITE]) * width

        def write(font, y, text, color):
            for x, bits in enumerate(font.columns(text)):
                for down in range(font.height):
                    if bits >> down & 1:
                        dots[y + down][x] = BLACK if dots[y + down][x] == WHITE else color

        write(LARGE, 1, self.title, BLACK) if len(self.title) <= COLUMNS else write(SMALL, 5, self.title, BLACK)
        for i, row in enumerate(self.rows):
            write(LARGE, TOP + 3 + i * ROW, row, WHITE)
        write(SMALL, 188, self.note, GRAY)
        write(LARGE, 214, self.enter, AMBER)
        return [bytes(row) for row in dots]

    @property
    def text(self):
        """The rows as one sentence."""
        return " ".join(row for row in self.rows if row)

    def __str__(self):
        rows = [f"[{row}]" if self.place and self.place[0] == i else row for i, row in enumerate(self.rows)]
        return " | ".join([self.title or "?", *(row or "" for row in rows), self.note or "", self.enter or "?"])
