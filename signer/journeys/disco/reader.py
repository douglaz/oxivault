"""Reads a picture of the panel as a person does: letters of one colour on a ground of another, wherever they
are. It knows the two fonts, and nothing about the pages of the firmware."""
from pathlib import Path
import re

FONTS = Path(__file__).resolve().parents[2] / "screen/font"


class Font:
    """Glyphs as columns, the topmost pixel in the lowest bit."""

    def __init__(self, name, width, height, scale, step):
        raw = (FONTS / name).read_bytes()
        across = (width + 7) // 8
        self.width, self.height, self.step = width * scale, height * scale, step
        self.columns = {}
        for i in range(95):
            glyph = raw[i * across * height:(i + 1) * across * height]
            rows = [int.from_bytes(glyph[y * across:(y + 1) * across], "big") for y in range(height)]
            columns = []
            for x in range(width):
                bits = sum(((1 << scale) - 1) << y * scale for y in range(height)
                           if rows[y] >> (across * 8 - 1 - x) & 1)
                columns += [bits] * scale
            self.columns[chr(32 + i)] = columns
        edge = width - 1 if width == 16 else width
        self.columns["␣"] = [
            sum(((1 << scale) - 1) << y * scale for y in range(height // 2, height - 2)
                if 1 <= x < edge - 1 and (x <= 2 or x >= edge - 3 or y >= height - 4))
            for x in range(width) for _ in range(scale)]
        # By the first column with ink, for a quick look.
        self.starts = [(letter, next(i for i, c in enumerate(columns) if c), columns)
                       for letter, columns in self.columns.items() if any(columns)]

    def render(self, text):
        """The columns of a line. Neighbours may share their edges."""
        line = [0] * ((len(text) - 1) * self.step + self.width)
        for i, letter in enumerate(text):
            for x, bits in enumerate(self.columns[letter]):
                line[i * self.step + x] |= bits
        return line


BIG = Font("title.bin", 12, 24, 2, 22)
SMALL = Font("body.bin", 16, 32, 1, 15)


class Line:
    """Letters in a row, and the place of their cells."""

    def __init__(self, text, font, x, y):
        self.text, self.font, self.x, self.y = text, font, x, y

    @property
    def middle(self):
        return self.x + len(self.text) * self.font.step // 2, self.y + self.font.height // 2

    def __repr__(self):
        return f"{self.text!r} at {self.x},{self.y}"


class Page:
    """A picture, upright. `lines` has all letters on it from the top down."""

    def __init__(self, path):
        self.lines, self.text, self.rows, self.colors = [], [], [], []
        if path is None:
            return
        magic, shape, depth, pixels = Path(path).read_bytes().split(b"\n", 3)
        assert (magic, shape, depth) == (b"P6", b"800 480", b"255"), path
        rows, numbers = [], {}
        # The panel's rows are the columns of the upright picture, from the right to the left.
        for row in range(479, -1, -1):
            part = pixels[row * 2400:(row + 1) * 2400]
            points = list(zip(part[::3], part[1::3], part[2::3]))
            for color in set(points) - numbers.keys():
                numbers[color] = len(numbers)
            rows.append(bytes(map(numbers.__getitem__, points)))
        self.colors, self.rows = list(numbers), rows
        for ink in range(len(self.colors)):
            table = bytes(ord("1") if i == ink else ord("0") for i in range(256))
            columns = [int(row.translate(table)[::-1], 2) for row in rows]
            self.lines += self._read(columns)
        self.lines.sort(key=lambda line: (line.y, line.x))
        self.text = [line.text for line in self.lines]

    def color(self, x, y):
        return self.colors[self.rows[x][y]]

    def _read(self, columns):
        """All lines in one colour."""
        everything = 0
        for bits in columns:
            everything |= bits
        runs = [match.span() for match in re.finditer("1+", bin(everything)[:1:-1])]
        found = []
        for top, bottom in self._bands(runs):
            found += self._band([bits >> top & (1 << bottom - top) - 1 for bits in columns], top, bottom)
        return found

    @staticmethod
    def _bands(runs):
        """The rows of ink that belong together. A letter has gaps, and rows of small letters almost none."""
        near = []
        for run in runs:
            if near and run[0] - near[-1][-1][1] <= 10:
                near[-1].append(run)
            else:
                near.append([run])
        for group in near:
            if group[-1][1] - group[0][0] <= BIG.height:
                yield group[0][0], group[-1][1]
                continue
            top, bottom = group[0]
            for start, end in group[1:]:
                if end - top > SMALL.height:
                    yield top, bottom
                    top = start
                bottom = end
            yield top, bottom

    def _band(self, columns, top, bottom):
        """The lines between two rows of the picture without ink."""
        found, x = [], 0
        # A surface has more rows than a letter.
        while bottom - top <= BIG.height and x < 480:
            if not columns[x]:
                x += 1
                continue
            best = max((line for font in (BIG, SMALL) for line in self._from(font, columns, x, top, bottom)),
                       key=lambda line: (len(line.text) * line.font.step, line.font is BIG), default=None)
            if best is None:
                x += 1
                continue
            found.append(best)
            x = best.x + len(best.text) * best.font.step
        return found

    def _from(self, font, columns, first, top, bottom):
        """What may begin at this column."""
        for letter, start, glyph in font.starts:
            left = first - start
            if left < 0:
                continue
            for y in range(max(bottom - font.height, 0), top + 1):
                shift = top - y
                if glyph[start] != columns[first] << shift:
                    continue
                text = ""
                while (at := left + len(text) * font.step) + font.width <= 480:
                    cell = [c << shift for c in columns[at:at + font.width]]
                    following = self._letter(font, cell, bool(text))
                    if following is None or following == " " and text.endswith(" "):
                        break
                    text += following
                text = text.rstrip()
                if text and self._whole(font, text, columns, left, y, shift):
                    yield Line(text, font, left, y)

    @staticmethod
    def _letter(font, cell, inside):
        shared = font.width - font.step
        for letter, glyph in font.columns.items():
            middle = slice(shared if inside else 0, font.step)
            if cell[middle] == glyph[middle] and all(g & ~c == 0 for g, c in zip(glyph, cell)):
                return letter
        return None

    def _whole(self, font, text, columns, left, y, shift):
        """Whether the cells have these letters, all of them, on a ground of one colour."""
        line = font.render(text)
        if [c << shift for c in columns[left:left + len(line)]] != line:
            return False
        paper = {self.rows[left + x][y + i] for x in range(len(line)) for i in range(0, font.height, 5)
                 if not line[x] >> i & 1}
        return len(paper) == 1

    def find(self, text):
        """The one place with these letters."""
        places = [line for line in self.lines if line.text == text]
        assert len(places) == 1, f"{text!r} is there {len(places)} times: {self.text}"
        return places[0]
