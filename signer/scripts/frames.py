"""The functions of a program for Cortex-M4, from its disassembly: how much each takes from the stack, and
what it calls."""

from functools import cache
import re, struct, subprocess, sys


# An instruction that counts here, with a condition behind its name.
CONDITIONAL = re.compile(r"(push|vpush|stmdb|vstmdb|strd?|movw?|subw?|ldr|b|bl|blx|bx)"
                         r"(?:eq|ne|cs|cc|mi|pl|vs|vc|hi|ls|ge|lt|gt|le|hs|lo)")


def tool(name, program, *flags):
    return subprocess.run([f"arm-none-eabi-{name}", *flags, program], check=True, capture_output=True,
                          text=True).stdout


def functions(program):
    """The bytes that each function takes, its calls by name, and who calls through a pointer."""
    frames, calls, pointers = {}, {}, {}
    for line in tool("objdump", program, "-d", "--no-show-raw-insn").splitlines():
        if start := re.match(r"[0-9a-f]+ <(.+)>:$", line):
            name = start[1]
            frames[name], calls[name], pointers[name], numbers = 0, set(), [], {}
            previous = ("", "")
            continue
        part = line.split("\t")
        if len(part) < 3:
            continue
        code, rest = part[1].strip(), part[2].split(";")[0].split("@")[0].strip()
        root = code.split(".")[0]
        if condition := CONDITIONAL.fullmatch(root):
            root = condition[1]
        if root in ("push", "vpush") or (root in ("stmdb", "vstmdb") and rest.startswith("sp!")):
            for first, last in re.findall(r"\b([rsd]\d+|lr|fp|sl|ip)(?:-([rsd]?\w+))?", rest):
                digits = [int(re.sub(r"\D", "", {"sl": "10", "fp": "11", "ip": "12", "lr": "14"}
                                     .get(r, r))) for r in (first, last or first)]
                frames[name] += (digits[1] - digits[0] + 1) * (8 if first[0] == "d" else 4)
        elif root in ("str", "strd") and (back := re.search(r"\[sp, #-(\d+)\]!", rest)):
            frames[name] += int(back[1])
        elif root in ("mov", "movw") and (number := re.fullmatch(r"(\w+), #(\d+)", rest)):
            # After a condition the register holds one of two numbers, so it counts as unknown.
            numbers[number[1]] = None if condition else int(number[2])
        elif root in ("sub", "subw") and (less := re.match(r"sp,(?: sp,)? (#\d+|\w+)$", rest)):
            # An unknown register fails here, and that is right: the frame would be unknown.
            frames[name] += int(less[1][1:]) if less[1][0] == "#" else numbers[less[1]]
        elif root in ("bl", "blx", "b"):
            if target := re.search(r"<([^+>]+)>", rest):
                # A branch to the first instruction can be a loop. A call saves a return address.
                if target[1] != name or root in ("bl", "blx"):
                    if target[1] == name and name.endswith(WIPE):
                        op, args = previous
                        if (name in calls[name] or op not in ("sub", "subs")
                                or not re.fullmatch(r"r0,(?: r\d+,)? #1", args)):
                            sys.exit(f"unexpected recursion in {name}")
                    calls[name].add(target[1])
            elif root == "blx":
                pointers[name].append((root, rest))
            elif root == "bl":
                sys.exit(f"unresolved direct call in {name}: {rest}")
        elif (root == "bx" and rest != "lr"
              or root == "mov" and rest.startswith("pc,") and rest != "pc, lr"
              or root == "ldr" and rest.startswith("pc,") and not rest.startswith("pc, [sp]")):
            pointers[name].append((root, rest))
        previous = root, rest
    return frames, calls, pointers


def panics(function):
    """Whether this is a function that ends the program."""
    return any(mark in function for mark in (
        "4core9panicking", "rust_begin_unwind", "4core6result13unwrap_failed",
        "4core6option13unwrap_failed", "4core3str16slice_error_fail",
    )) or bool(re.search(r"4core5slice5index\d+slice_\w+_fail", function))


def secret_boundaries(program):
    """The separately wiped callers need real calls into these functions."""
    symbols = tool("nm", program, "--demangle=rust")
    functions = re.findall(r"^[0-9a-f]+ [tT] (.+)$", symbols, re.M)
    for name in ("review::Review>::new", "account::descriptor_for", "claims::receiving_address",
                 "shared_wallet::WalletSession>::new", "shared_wallet::RegisteredSession>::open",
                 "approval::save_approval", "account::shared_key", "shared_review::SharedSigningRequest>::sign",
                 ">::wallet_card", ">::wallet_code", ">::export_key"):
        assert any(name in symbol for symbol in functions), f"{name} has no separate frame"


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


# These are the address-taken functions in the pinned M4 build of libsecp256k1.
# Its hash context uses the portable SHA-256 transform on this target. The signer uses
# the default nonce functions and does not install any custom callbacks.
SECP = "rustsecp256k1_v0_14_"
INDIRECT = {
    SECP + "callback_call": (1, (SECP + "default_error_callback_fn",
                                SECP + "default_illegal_callback_fn")),
    SECP + "sha256_write": (2, (SECP + "sha256_transform",)),
    SECP + "ecdsa_sign": (1, ("nonce_function_rfc6979",)),
    SECP + "schnorrsig_sign_internal": (1, ("nonce_function_bip340",)),
}
WIPE = "22oxivault_signer_screen6secret10wipe_stack"


def deepest(name, frames, calls, pointers, *, leave_out=(), indirect=INDIRECT, wipe_depth=24):
    """A bound and its path. Resolve each reachable indirect call before following the edges."""
    active = set()

    @cache
    def visit(function):
        if function in active:
            sys.exit(f"{function} calls itself")
        active.add(function)
        children = set(calls[function])
        if sites := pointers[function]:
            if re.search(r"17oxivault_signer_q4boot4call$", function):
                # The boot program switches to its own reserved stack. Count the local push.
                count, targets = 1, ()
                if sites[0][0] != "blx":
                    sys.exit(f"the boot call has changed: {function}")
            else:
                count, targets = indirect.get(function, (0, ()))
            if len(sites) != count or any(target not in frames for target in targets):
                sys.exit(f"unresolved indirect calls in {function}: {sites}")
            children.update(targets)

        repeats = 1
        if function.endswith(WIPE) and function in children:
            children.remove(function)
            repeats = wipe_depth
        below = [visit(child) for child in children
                 if child in frames and child not in leave_out and not panics(child)]
        size, path = max(below, default=(0, []))
        active.remove(function)
        return repeats * frames[function] + size, [function, *path]

    return visit(name)
