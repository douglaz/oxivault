"""The functions of a program for Cortex-M4, from its disassembly: how much each takes from the stack, and
what it calls."""

import re, struct, subprocess, sys


def tool(name, program, *flags):
    return subprocess.run([f"arm-none-eabi-{name}", *flags, program], check=True, capture_output=True,
                          text=True).stdout


def functions(program):
    """The bytes that each function takes, its calls by name, and who calls through a pointer."""
    frames, calls, pointers = {}, {}, set()
    for line in tool("objdump", program, "-d", "--no-show-raw-insn").splitlines():
        if start := re.match(r"[0-9a-f]+ <(.+)>:$", line):
            name = start[1]
            frames[name], calls[name], numbers = 0, set(), {}
            continue
        part = line.split("\t")
        if len(part) < 3:
            continue
        code, rest = part[1].strip(), part[2].split(";")[0].split("@")[0].strip()
        root = code.split(".")[0]
        if root in ("push", "vpush") or (root in ("stmdb", "vstmdb") and rest.startswith("sp!")):
            for first, last in re.findall(r"\b([rsd]\d+|lr|fp|sl|ip)(?:-([rsd]?\w+))?", rest):
                digits = [int(re.sub(r"\D", "", {"sl": "10", "fp": "11", "ip": "12", "lr": "14"}
                                     .get(r, r))) for r in (first, last or first)]
                frames[name] += (digits[1] - digits[0] + 1) * (8 if first[0] == "d" else 4)
        elif root == "str" and (back := re.search(r"\[sp, #-(\d+)\]!", rest)):
            frames[name] += int(back[1])
        elif root in ("mov", "movw") and (number := re.fullmatch(r"(\w+), #(\d+)", rest)):
            numbers[number[1]] = int(number[2])
        elif root in ("sub", "subw") and (less := re.match(r"sp,(?: sp,)? (#\d+|\w+)$", rest)):
            # An unknown register fails here, and that is right: the frame would be unknown.
            frames[name] += int(less[1][1:]) if less[1][0] == "#" else numbers[less[1]]
        elif root in ("bl", "b") or re.fullmatch(r"b(eq|ne|cs|cc|mi|pl|vs|vc|hi|ls|ge|lt|gt|le|hs|lo)", root):
            if target := re.search(r"<([^+>]+)>", rest):
                calls[name].add(target[1])
        elif code == "blx" or (root == "bx" and rest != "lr"):
            pointers.add(name)
    return frames, calls, pointers


def panics(function):
    """Whether this is a function that ends the program."""
    return any(mark in function for mark in ("panick", "rust_begin_unwind", "_3fmt", "fail"))


def spread(twelve):
    """The constant in 12 bits of an instruction (DDI 0403, ThumbExpandImm)."""
    byte = twelve & 0xFF
    if twelve >> 10 == 0:
        return byte * (1, 0x0001_0001, 0x0100_0100, 0x0101_0101)[twelve >> 8 & 3]
    value, turn = 0x80 | byte & 0x7F, twelve >> 7
    return (value >> turn | value << 32 - turn) & 0xFFFF_FFFF


def addresses(ranges, code, program, start):
    """Where a program that begins at `start` could have an address in one of these ranges from: a word, or
    an instruction with it."""
    # What the program runs at which place. The constants between its functions have names with a point.
    lines = re.findall(r"^ *([0-9a-f]+):\t([0-9a-f]{4}(?: [0-9a-f]{4})?) +\t[^.]", tool("objdump", program, "-d"), re.M)
    starts = {int(at, 16) - start: words for at, words in lines}
    run = {at + i for at, words in starts.items() for i in range(0, len(words) // 2, 2)}
    found = []
    for at in range(0, len(code) - 3, 2):
        a, b = struct.unpack_from("<HH", code, at)
        if at % 4 == 0 and at not in run and any((a | b << 16) in range for range in ranges):
            found.append((at, "word"))
        # The second half of an instruction looks like another one now and then.
        if len(starts.get(at, "")) < 9:
            continue
        assert starts[at] == f"{a:04x} {b:04x}", "the program is not the one in the image"
        twelve = (a >> 10 & 1) << 11 | (b >> 12 & 7) << 8 | b & 0xFF
        # movt: the upper half of a constant.
        if a & 0xFBF0 == 0xF2C0 and b >> 15 == 0 and any(
                (a & 15) << 12 | twelve == range.start >> 16 for range in ranges):
            found.append((at, "movt"))
        # Any calculation with a constant.
        if a & 0xFA00 == 0xF000 and b >> 15 == 0 and any(spread(twelve) in range for range in ranges):
            found.append((at, "constant"))
    return found


def deepest(name, frames, calls, above=()):
    if name in above:
        sys.exit(f"{name} calls itself")
    below = [deepest(c, frames, calls, (*above, name)) for c in calls[name] - {name}
             if c in frames and not panics(c)]
    return frames[name] + max(below, default=0)
