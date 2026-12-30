"""Check declaration modifiers in our Lean sources, including generated files."""

import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

# Comments, raw strings, strings, letters in quotes, and quoted names hold no code.
CODE = re.compile(r"""/-|--[^\n]*|\br(?P<marks>\#*)".*?"(?P=marks)|"(?:\\.|[^"\\])*"
    |(?<![\w'!?])'(?:\\[^\n]?[^'\n]*|[^'\\\n])'|«[^»]*»|\b(?P<word>partial|opaque|unsafe)\b""", re.S | re.X)
COMMENT = re.compile(r"/-|-/")
# What a tool builds lies beside the file that tells it to. Elsewhere such a name is a folder like others.
BUILT = {"flake.nix": {".deps", ".work"}, "Cargo.toml": {"target"}, "lean-toolchain": {".lake"}}


def modifiers(text):
    depth, at = 0, 0
    while match := (COMMENT if depth else CODE).search(text, at):
        at = match.end()
        if match[0] == "/-":
            depth += 1
        elif depth:
            depth -= 1
        elif match["word"]:
            yield text.count("\n", 0, match.start()) + 1, match["word"]


def violations(root):
    def unreadable(error):
        raise error

    for directory, folders, files in os.walk(root, onerror=unreadable):
        built = set().union(*(names for file, names in BUILT.items() if file in files))
        folders[:] = sorted(set(folders) - built)
        for name in sorted(files):
            if name.endswith(".lean"):
                path = Path(directory) / name
                for n, keyword in modifiers(path.read_text()):
                    yield path, n, keyword


if sys.argv[1] == "--test":
    with TemporaryDirectory() as temporary:
        root = Path(temporary)
        for folder in (root, root / "Generated", root / "target"):
            folder.mkdir(exist_ok=True)
            path = folder / "Planted.lean"
            for keyword, declaration in (
                ("partial", "partial def planted : Nat := 0"),
                ("opaque", "opaque planted : Nat := 0"),
                ("unsafe", "unsafe def planted : Nat := 0"),
            ):
                path.write_text("/- partial /- unsafe -/ opaque -/\n-- opaque\n"
                                """def a' : Char := '"'; def b := r#"text " /- "#; def c := '\\''\n"""
                                + declaration + """\ndef d := '"'; def e := "unsafe"\n""")
                assert list(violations(root)) == [(path, 4, keyword)]
            path.unlink()
else:
    root = Path(sys.argv[1])
    assert root.is_dir(), root
    found = list(violations(root))
    for path, n, keyword in found:
        print(f"{path}:{n}: forbidden declaration modifier {keyword}", file=sys.stderr)
    sys.exit(bool(found))
