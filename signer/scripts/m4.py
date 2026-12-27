"""m4.py PROGRAM: code and worst stack of the whole signer for Cortex-M4, with the screens, the curve and
all other libraries. Fails above 24 KB without the curve, or if a frame of anything else is above 4 KB.

Reads the disassembly. A function's frame is everything that it takes from the stack, and the worst case
is the deepest path of calls. A call through a pointer counts as a call of every function of
libsecp256k1 that is only used that way. Paths into a panic are left out: they end the program.
"""

import re, sys

from frames import functions, panics, tool

PROGRAM = sys.argv[1]
run = lambda name, *flags: tool(name, PROGRAM, *flags)
frames, calls, pointers = functions(PROGRAM)

SECP = "rustsecp256k1_"
called = set().union(*calls.values())
unnamed = {f for f in frames if f.startswith(SECP) and f not in called and "callback" not in f}
for name in pointers:
    if name.startswith(SECP):
        calls[name] |= unnamed


def deepest(name, leave_out=(), above=()):
    """The bytes and the functions of the deepest path from here."""
    assert name not in above, f"{name} calls itself"
    below = [deepest(c, leave_out, (*above, name)) for c in calls[name] - {name}
             if c in frames and not panics(c) and c not in leave_out]
    size, path = max(below, default=(0, []))
    return frames[name] + size, [name, *path]


def reached(name):
    """All functions that are called from here."""
    found, new = set(), {name}
    while new:
        found |= new
        new = {c for f in new for c in calls[f] if c in frames and not panics(c)} - found
    return found


PARTS = {"core": ("oxivault_signer_core",),
         "screens": ("oxivault_signer_screen", "device_"),
         "QR codes": ("qrcodegen_no_heap",), "unpacking": ("miniz_oxide",),
         "libsecp256k1": ("secp256k1", "oxivault_signer_curve"),
         "HACL*": ("Hacl", "FStar"), "the rest": ("",)}

def part_of(symbol):
    """The part that comes first in the name. Generic code has the names of its parameters behind it."""
    at = {p: min((symbol.find(m) for m in marks if m in symbol), default=1 << 20)
          for p, marks in PARTS.items() if p != "the rest"}
    part = min(at, key=at.get)
    if at[part] < 1 << 20:
        return part
    # Functions of HACL* without its prefix.
    return "HACL*" if re.match(r"(q[a-z]|point_|mul|add4|bn_|load_|store_|is_qelem|modq|"
                               r"ecmult_endo|precomp)", symbol) else "the rest"


sizes = dict.fromkeys(PARTS, 0)
for size, kind, symbol in re.findall(r"^[0-9a-f]+ ([0-9a-f]+) (\w) (\S+)$", run("nm", "-S"), re.M):
    if kind in "tTrR":
        sizes[part_of(symbol)] += int(size, 16)
print("Cortex-M4, the whole signer: " + run("size").splitlines()[1].split()[0] + " bytes of code and "
      "constants, " + run("size").splitlines()[1].split()[2] + " bytes of static memory")
for part, size in sizes.items():
    print(f"  {part:14} {size:6} bytes of named code and constants")

operations = {}
for what in "public_key", "add", "negate", "sign", "verify", "sign_schnorr", "verify_schnorr":
    operations[what], = [f for f in frames if "oxivault_signer_curve" in f and "5curve5Curve" in f
                         and f.endswith(f"{len(what)}{what}")]
entries = [f for f in frames if f.startswith("device_")]
core = max(deepest(e, operations.values()) for e in entries)[0]
print(f"worst stack: all but the curve {core}")
for what, function in operations.items():
    print(f"  curve: {what:10} {deepest(function)[0]:6}")
size, path = max(deepest(e) for e in entries)
print(f"  everything        {size:6}")
if "-v" in sys.argv:
    print("\n".join(f"{frames[f]:7} {f}" for f in path))
curve = lambda f: part_of(f) in ("libsecp256k1", "HACL*")
largest, function = max((frames[f], f) for path in entries for f in reached(path) if not curve(f))
print(f"  largest frame outside the curve library {largest}: {function}")
if core >= 24 * 1024 or largest > 4096:
    sys.exit("too much stack")
