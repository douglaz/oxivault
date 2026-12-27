"""sizes.py FOLDER...: code, constants, writable data and stack of the core for each target.

Each function has its own section. Count every relocation to another function as a call, including
tail calls and references through Xtensa literal pools. Take the largest sum down any path, starting
at every function. The only indirect call in the harness is the screen callback, which can ask for a
page while device_sign is on the stack. As before, the external curve, the callback's own frame and
compiler helpers such as memcpy are outside the core.

Reads the object files in the archive: any ELF machine, 32 or 64 bit, little endian.
"""

import functools
import pathlib
import re
import struct
import subprocess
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
    symbol = re.sub(r"NtCs[0-9a-zA-Z]+_22oxivault_signer_device.*$", "", symbol)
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


def bound(frames, libraries):
    sizes = {name.removeprefix(".text."): size for size, name in frames}
    assert len(sizes) == len(frames), "expected one frame per function"
    calls = {name: set() for name in sizes}
    # readelf -W keeps the complete symbol names. REL and RELA differ only after the symbol.
    listing = subprocess.check_output(["env", "LC_ALL=C", "readelf", "-Wr", *libraries], text=True)
    caller = None
    for line in listing.splitlines():
        if line.startswith("Relocation section"):
            section = line.split("'")[1]
            match = re.fullmatch(r"\.rela?\.(?:text|literal)\.(.+)", section)
            caller = match[1] if match else None
            assert caller is None or caller in sizes, section
        elif caller and " R_" in line:
            target = line.split()[4].removeprefix(".text.")
            if target in sizes:
                calls[caller].add(target)
            elif "oxivault_signer_" in target and not target.startswith((".literal.", ".rodata.")):
                raise ValueError(f"missing stack record for {target}")
    for entry in ("device_sign", "device_wallet", "device_account", "device_page"):
        assert calls[entry], f"no relocations from {entry}"
    calls["device_sign"].add("device_page")

    visiting = set()

    @functools.cache
    def deepest(name):
        if name in visiting:
            raise ValueError(f"recursive call to {name}")
        visiting.add(name)
        size, path = max((deepest(c) for c in calls[name]), default=(0, ()))
        visiting.remove(name)
        return sizes[name] + size, (name, *path)

    return max(map(deepest, sizes))


WRITE, ALLOC, EXEC = 1, 2, 4
LARGEST, TOTAL = 4 * 1024, 24 * 1024
good = True
print(f"{'target':30} {'code':>6} {'constants':>9} {'statics':>7} {'deepest':>10} "
      f"{'largest':>7}  of")
for folder in map(pathlib.Path, sys.argv[1:]):
    code = constants = statics = 0
    frames = []
    functions = set()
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
                if size and not name.startswith(".literal."):
                    assert name.startswith(".text."), name
                    functions.add(name)
            # Constants with addresses in them, which are written once when the program is loaded.
            elif flags & WRITE and not name.startswith(".data.rel.ro"):
                statics += size
            elif flags & ALLOC and not name.startswith((".eh_frame", ".ARM.ex")):
                constants += size
    assert code and frames, f"nothing measured in {folder}"
    assert functions == {name for _, name in frames}, "missing stack sizes"
    depth, path = bound(frames, libraries)
    size, function = max(frames)
    print(f"{folder.name:30} {code:6} {constants:9} {statics:7} "
          f"{depth:10} {size:7}  {readable(function)}")
    print("  " + " -> ".join(map(readable, path)))
    good &= size <= LARGEST and depth < TOTAL
if not good:
    sys.exit("too much stack")
