"""sizes.py FOLDER...: code, constants, writable data and stack of the core for each target.

Fails if a stack frame is above 4 KB, or all frames together are not below 24 KB. No function of the
core calls itself, so all frames together are more than any call can use. The part for QR codes, the
updater and all the rest are added up apart, because none calls another. Not counted is what the compiler's own
`memcpy` and the like need.

Reads the object files in the archive: any ELF machine, 32 or 64 bit, little endian.
"""

import pathlib
import re
import struct
import sys


def members(archive):
    """The files in an `ar` archive."""
    assert archive[:8] == b"!<arch>\n"
    at = 8
    while at < len(archive):
        size = int(archive[at + 48:at + 58])
        yield archive[at + 60:at + 60 + size]
        at += 60 + size + size % 2


def sections(elf):
    """(name, flags, index of the section it describes, contents, size) of each section."""
    wide = elf[4] == 2
    offset, = struct.unpack_from("<Q" if wide else "<I", elf, 40 if wide else 32)
    each, count, names = struct.unpack_from("<HHH", elf, 58 if wide else 46)
    heads = [struct.unpack_from("<IIQQQQII" if wide else "<IIIIIIII", elf, offset + i * each)
             for i in range(count)]
    strings = heads[names][4]
    for name, kind, flags, _, start, size, link, _ in heads:
        start_of_name = strings + name
        text = elf[start_of_name:elf.index(b"\0", start_of_name)].decode()
        yield text, flags, link, elf[start:start + size] if kind != 8 else b"", size


def stack_sizes(contents, pointer):
    """Each entry is an address followed by a number in LEB128."""
    at = 0
    while at < len(contents):
        at += pointer
        value = shift = 0
        while True:
            byte = contents[at]
            at += 1
            value |= (byte & 0x7F) << shift
            shift += 7
            if byte < 0x80:
                break
        yield value


def readable(symbol):
    """`..19oxivault_signer_core6reviewNtB2_6Review3new` becomes `review::Review::new`."""
    # What is left out refers back to an earlier part of the name.
    symbol = re.sub(r"B[0-9a-z]*_", "", symbol)
    if "oxivault_signer_core" not in symbol:
        return symbol
    parts, at = [], symbol.index("oxivault_signer_core") + len("oxivault_signer_core")
    while found := re.compile(r"[1-9]\d*").search(symbol, at):
        end = found.end() + int(found.group())
        if symbol[found.end() - 1:found.end()] and end <= len(symbol) and \
                re.fullmatch(r"[A-Za-z_]\w*", symbol[found.end():end]) and int(found.group()) > 2:
            parts.append(symbol[found.end():end])
            at = end
        else:
            at = found.end()
    return "::".join(parts) or symbol


# The parts beside the signer, and what else each of them uses, which counts in both.
PARTS = {
    ("bbqr", "joining", "splitting"): ("address::five_bits",),
    ("image", "unwrapping", "updater"): ("hash", "sha256"),
}
HARMLESS = "Refusal", "problem", "Problem"
source = pathlib.Path(__file__).parent.parent / "core/src"
for file in source.glob("*.rs"):
    used = set(re.findall(r"crate::(\w+(?:::[a-z]\w*)?)", file.read_text()))
    if file.stem in ("lib", "tests"):
        continue
    for part, shared in PARTS.items():
        if file.stem in part:
            assert all(u in shared or u.split("::")[0] in part + shared + HARMLESS for u in used), (file, used)
        else:
            assert not any(u.split("::")[0] in part for u in used), (file, used)


def bound(frames):
    """More than any call can use."""
    names = [(size, readable(symbol)) for size, symbol in frames]
    beside = [name for part in PARTS for name in part]
    sums = [sum(size for size, name in names if name.split("::")[0] not in beside)]
    for part, shared in PARTS.items():
        own = [size for size, name in names if name.split("::")[0] in part]
        assert own and len(own) < len(names) / 3
        sums.append(sum(own) + sum(size for size, name in names
                                   if name in shared or name.split("::")[0] in shared))
    return max(sums)


WRITE, ALLOC, EXEC = 1, 2, 4
LARGEST, TOTAL = 4 * 1024, 24 * 1024
good = True
print(f"{'target':30} {'code':>6} {'constants':>9} {'statics':>7} {'all frames':>10} "
      f"{'largest':>7}  of")
for folder in map(pathlib.Path, sys.argv[1:]):
    code = constants = statics = 0
    frames = []
    # The core, and the calls of firmware with what they need of the core's generic code.
    libraries = [found for name in ("core", "device")
                 for found in folder.glob(f"*/release/**/liboxivault_signer_{name}-*.rlib")]
    assert len(libraries) == 2, libraries
    for member in (m for path in libraries for m in members(path.read_bytes())):
        if member[:4] != b"\x7fELF":
            continue
        found = list(sections(member))
        for name, flags, link, contents, size in found:
            if name == ".stack_sizes":
                pointer = 8 if member[4] == 2 else 4
                frames += [(s, found[link][0]) for s in stack_sizes(contents, pointer)]
            elif flags & EXEC:
                code += size
            # Constants with addresses in them, which are written once when the program is loaded.
            elif flags & WRITE and not name.startswith(".data.rel.ro"):
                statics += size
            elif flags & ALLOC and not name.startswith((".eh_frame", ".ARM.ex")):
                constants += size
    assert code and frames, f"nothing measured in {folder}"
    size, function = max(frames)
    print(f"{folder.name:30} {code:6} {constants:9} {statics:7} "
          f"{bound(frames):10} {size:7}  {readable(function)}")
    good &= size <= LARGEST and bound(frames) < TOTAL
if not good:
    sys.exit("too much stack")
