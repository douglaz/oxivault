"""Check declaration modifiers in our Lean sources, including generated files."""

import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

CODE = re.compile(r'/-|--[^\n]*|"(?:\\.|[^"\\])*"|«[^»]*»|\b(partial|opaque|unsafe)\b', re.S)
COMMENT = re.compile(r"/-|-/")
BUILD_FOLDERS = {".deps", ".lake", ".work", "target"}


def modifiers(text):
    depth, at = 0, 0
    while match := (COMMENT if depth else CODE).search(text, at):
        at = match.end()
        if match[0] == "/-":
            depth += 1
        elif depth:
            depth -= 1
        elif match[1]:
            yield text.count("\n", 0, match.start()) + 1, match[1]


def violations(root):
    def unreadable(error):
        raise error

    for directory, folders, files in os.walk(root, onerror=unreadable):
        folders[:] = sorted(folder for folder in folders if folder not in BUILD_FOLDERS)
        for name in sorted(files):
            if name.endswith(".lean"):
                path = Path(directory) / name
                for n, keyword in modifiers(path.read_text()):
                    yield path, n, keyword


if sys.argv[1] == "--test":
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        for folder in (root, root / "Generated"):
            folder.mkdir(exist_ok=True)
            path = folder / "Planted.lean"
            for keyword, declaration in (
                ("partial", "partial def planted : Nat := 0"),
                ("opaque", "opaque planted : Nat := 0"),
                ("unsafe", "unsafe def planted : Nat := 0"),
            ):
                path.write_text("/- partial /- unsafe -/ opaque -/\n-- opaque\n" + declaration + "\n")
                assert list(violations(root)) == [(path, 3, keyword)]
            path.unlink()
else:
    root = Path(sys.argv[1])
    assert root.is_dir(), root
    found = list(violations(root))
    for path, n, keyword in found:
        print(f"{path}:{n}: forbidden declaration modifier {keyword}", file=sys.stderr)
    sys.exit(bool(found))
