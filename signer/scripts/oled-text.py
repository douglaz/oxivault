"""Check every static OLED row and message without traversing the screens."""

import ast
from pathlib import Path
import re
import sys

SIGNER = Path(__file__).resolve().parents[1]
COLUMNS = 21
TITLE_COLUMNS = 26
LEGEND_COLUMNS = 25
ROWS = 6

# The review stays in the core, whose Page bounds its rows and title. The face's
# formatted values use Line or slices. Native key legend pairs use const keys!().
sources = [
    "screen/src/app.rs",
    "screen/src/backup.rs",
    "screen/src/shared.rs",
    "screen/src/dice.rs",
    "screen/src/keys.rs",
    "screen/src/oled.rs",
    "screen/src/receiving.rs",
    "screen/src/reason.rs",
    "screen/src/ui.rs",
    "firmware/src/trial.rs",
    "updater/src/flow.rs",
    "updater/src/pages.rs",
]
sources += [str(p.relative_to(SIGNER)) for p in sorted((SIGNER / "screen/src/mk4").rglob("*.rs"))]
# A bare byte string is a row. Recognize titles passed directly to page
# constructors and labels written in Screen. Native legend pairs are also
# checked together by the compiler via keys!().
title = re.compile(
    r"\b(?:title:\s*|(?:Page::new|page|tell|choose|choose_available|review_rows|words_page)\(\s*)\Z"
)
legend = re.compile(r'\b(?:(?:left|right):\s*|keys!\(\s*(?:b"[^"]*",\s*)?)\Z')
# The device uses these for its card test and phone key map, never as text.
other_data = {
    ("screen/src/mk4/typing.rs", b"22233344455566677778889999"),
    ("firmware/src/trial.rs", b"This file was written by the trial image of oxivault.\r\n"),
}

# Match comments together with strings, so a // inside a string stays text.
tokens = re.compile(r"b?'(?:[^'\\\n]|\\.)'|" r'//[^\n]*|/\*.*?\*/|(?:b?r\#*".*?"\#*|b?"(?:[^"\\]|\\.)*")', re.S)


def wrapped(text):
    """The same breaks as Screen::wrap, with a row limit on the remainder."""
    for _ in range(ROWS):
        if len(text) <= COLUMNS:
            return True
        stop = text.rfind(" ", 0, COLUMNS + 1)
        text = text[COLUMNS if stop < 0 else stop:].lstrip()
    return not text


def fits(filename, before, token):
    if token.startswith(("r", "br")):
        return False, "use an ordinary string so its OLED width can be checked"
    value = ast.literal_eval(token)
    if isinstance(value, str):
        return value.isascii() and wrapped(value), "message exceeds six OLED rows"
    max_width = (TITLE_COLUMNS if title.search(before) else
                 LEGEND_COLUMNS if legend.search(before) else COLUMNS)
    return len(value) <= max_width or (filename, value) in other_data, f"exceeds {max_width} OLED columns"


failed = False
for filename in sources:
    source = (SIGNER / filename).read_text()
    for match in tokens.finditer(source):
        token = match.group()
        if token.startswith(("/", "'", "b'")):
            continue
        good, reason = fits(filename, source[max(0, match.start() - 100):match.start()], token)
        if not good:
            lineno = source.count("\n", 0, match.start()) + 1
            print(f"FAIL {filename}:{lineno}: {token} {reason}", file=sys.stderr)
            failed = True
sys.exit(failed)
