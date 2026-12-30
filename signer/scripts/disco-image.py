"""disco-image.py PROGRAM.elf: checks an image for the STM32F469I-DISCO, with its raw image beside it.

- No stack frame is above 4 KB, but for the verifier of HACL*, whose files are used as they are. The
  deepest path takes at most two thirds of the stack. Paths into a panic are left out: they end in a reset.
- No variable is in the image: all of them begin with zeros, which the start writes.
- The parts that are scanned are in the outer memory, and all other variables inside the chip.
- No constant is the address of a register of one of the two USB controllers.
"""

import pathlib, re, sys

from frames import addresses, deepest, functions, secret_boundaries, tool

PROGRAM = pathlib.Path(sys.argv[1])
FRAME, STACK = 4096, 64 * 1024
# The verifier, with all that the compiler puts into it.
HACL = {"Hacl_K256_ECDSA_ecdsa_verify_hashed_msg": 5700}
INSIDE, OUTSIDE = range(0x2000_0000, 0x2005_0000), range(0xC010_0000, 0xC100_0000)
# RM0386, "USB on-the-go full-speed" and "high-speed", memory maps.
USB = [range(0x5000_0000, 0x5000_1000), range(0x4004_0000, 0x4004_1000)]

name = PROGRAM.stem
disassembly = tool("objdump", PROGRAM, "-d", "--no-show-raw-insn")
reset = re.search(r"^[0-9a-f]+ <Reset>:\n(.*?)(?:\n\n|\Z)", disassembly, re.M | re.S)
assert reset and re.search(r"\bvldmia\s+.*\{s0-s31\}", reset[1]), "Reset does not clear the FP registers"
frames, calls, pointers = functions(PROGRAM)
if name == "signer":
    secret_boundaries(PROGRAM)
assert all(frames.get(function, 0) <= size for function, size in HACL.items()), "the verifier's frame"
largest = max(frames.keys() - HACL, key=frames.get)
stack, _ = deepest("start", frames, calls, pointers)
print(f"{name}: largest frame {frames[largest]} ({largest}), deepest stack {stack}")
assert frames[largest] <= FRAME and 3 * stack <= 2 * STACK, "too large"
sizes = [0, 0]
for at, size, kind, symbol in re.findall(r"^([0-9a-f]+) ([0-9a-f]+) ([bBdD]) (\S+)$", tool("nm", PROGRAM, "-S"), re.M):
    assert kind in "bB", f"{symbol} is in the image"
    at, size = int(at, 16), int(size, 16)
    outside = "5OUTER" in symbol
    sizes[outside] += size
    memory = OUTSIDE if outside else INSIDE
    assert at in memory and at + size - 1 in memory, symbol
print(f"{name}: {sizes[0]} bytes of variables inside the chip, {sizes[1]} outside")
assert (sizes[0] > 160 * 1024 and sizes[1] > 160 * 1024) == (name == "signer")
found = addresses(USB, PROGRAM.with_suffix(".bin").read_bytes(), PROGRAM, 0x0800_0000)
assert not found, f"addresses of a USB controller: {found}"
print(f"{name}: no address of a USB controller")
