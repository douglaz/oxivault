"""firmware.py FOLDER: checks the finished images signer.dfu and trial.dfu, with their programs beside them.

- The updater and everything around it, which is the trial image, has at most 128 KB of code and
  constants, and the image with the signer at most 512 KB.
- No stack frame is above 4 KB, but for the verifier of HACL*, whose files are used as they are. The
  deepest path takes at most two thirds of the stack. Paths into a panic are left out: they end in a
  reset.
- The large buffers of the signer are in the second and third inner memory and all other variables in the
  first, away from the 8 KB of the boot program. Nothing is linked to the outer memory.
- The signer's image does not touch the USB plug: no constant in it is the address of one of the plug's
  registers. In the trial image the same search has to find them.

Then it counts the `unsafe` blocks and functions of the hardware crate.
"""

import pathlib, re, struct, sys

from frames import addresses, deepest, functions, secret_boundaries, tool

FOLDER = pathlib.Path(sys.argv[1])
CODE = {"signer": 512 * 1024, "trial": 128 * 1024}
FRAME, STACK = 4096, 64 * 1024
# The verifier, with all that the compiler puts into it.
HACL = {"Hacl_K256_ECDSA_ecdsa_verify_hashed_msg": 5700}
# Where the variables may be.
FIRST, OTHERS = range(0x2000_0000, 0x2003_0000), range(0x2003_0000, 0x2009_E000)
# All registers that control the plug (RM0432, "USB on-the-go full-speed", memory map). What is behind
# them only moves data.
PLUG = range(0x5000_0000, 0x5000_1000)


def image(file):
    """The one image in a DfuSe file: behind 11 + 274 + 8 bytes, before 16 of the end."""
    data = file.read_bytes()
    size, = struct.unpack_from("<I", data, 289)
    assert data[:5] == b"DfuSe" and len(data) == 293 + size + 16, file
    return data[293:293 + size]


for name in sys.argv[2:] or ("signer", "trial"):
    program = FOLDER / f"{name}.elf"
    text, data, bss = map(int, tool("size", program).splitlines()[1].split()[:3])
    assert data == 0, f"{name}: variables must start with zeros"
    frames, calls, pointers = functions(program)
    if name == "signer":
        secret_boundaries(program)
    exceptions = HACL if name == "signer" else {}
    for function in exceptions:
        if size := frames.get(function):
            print(f"{name}: {function} frame {size}, limit {exceptions[function]}")
            assert size <= exceptions[function], f"{function} exceeds its frame limit"
    largest = max(frames.keys() - exceptions, key=frames.get)
    # The assembly wipe resets SP before branching to either continuation.
    roots = ("oxivault_start", *(f for f in frames if f.endswith(
        ("17oxivault_signer_q5power8stay_off", "17oxivault_signer_q5leave7restart"))))
    stack, _ = max(deepest(root, frames, calls, pointers) for root in roots)
    print(f"{name}: {text} bytes of code and constants, {data + bss} of variables, largest other frame "
          f"{frames[largest]} ({largest}), deepest stack {stack}")
    assert text + data <= CODE[name] and frames[largest] <= FRAME and 3 * stack <= 2 * STACK, "too large"
    upper = 0
    for at, size, symbol in re.findall(r"^([0-9a-f]+) ([0-9a-f]+) [bBdD] (\S+)$",
                                       tool("nm", program, "-S"), re.M):
        at, size = int(at, 16), int(size, 16)
        large = "5UPPER" in symbol
        upper += size * large
        assert at in (OTHERS if large else FIRST) and at + size - 1 in (OTHERS if large else FIRST), symbol
    print(f"{name}: {upper} bytes of variables in the second and third memory, none in the outer one")
    assert (upper > 400 * 1024) == (name == "signer")
    found = addresses([PLUG], image(FOLDER / f"{name}.dfu"), program, 0x0802_0000)
    print(f"{name}: {len(found)} constants that are addresses of the USB plug")
    assert bool(found) == (name == "trial"), found

source = pathlib.Path(__file__).parent.parent
for folder in "q", "firmware", "updater", "files":
    texts = [f.read_text() for f in (source / folder / "src").rglob("*.rs")]
    code = [re.sub(r"//.*", "", t) for t in texts]
    blocks = sum(len(re.findall(r"\bunsafe\b(?!\()", c)) for c in code)
    inside = 0
    for c in code:
        for start in re.finditer(r"\bunsafe\b[^;{]*\{", c):
            depth, at = 1, start.end()
            while depth:
                depth += {"{": 1, "}": -1}.get(c[at], 0)
                at += 1
            inside += len([l for l in c[start.start():at].splitlines() if l.strip()])
    print(f"{folder}: {sum(len(c.splitlines()) for c in texts)} lines, {blocks} times unsafe, "
          f"{inside} lines of code in them")
    assert folder == "q" or not blocks
