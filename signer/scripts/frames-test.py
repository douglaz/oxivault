"""Assemble stack-check examples with the same tools that read the firmware."""

from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from frames import WIPE, deepest, functions


def rejected(run, message):
    try:
        run()
    except SystemExit as error:
        assert message in str(error), error
    else:
        raise AssertionError(f"accepted {message}")


with TemporaryDirectory() as directory:
    folder = Path(directory)
    assembly = folder / "frames.s"
    obj, elf = folder / "frames.o", folder / "frames.elf"
    wipe = f"test{WIPE}"
    assembly.write_text(rf"""
.syntax unified
.thumb
.text
.macro function name
    .global \name
    .type \name, %function
    .thumb_func
\name:
.endm
function recursive
    push {{lr}}
    bl recursive
    pop {{pc}}
function indirect
    push {{lr}}
    blx r3
    pop {{pc}}
function shallow
    bx lr
function stack_store
    push {{lr}}
    strd r0, r1, [sp, #-8]!
    add sp, #8
    pop {{pc}}
function {wipe}
    push {{lr}}
    cmp r0, #1
    bls 1f
    subs r0, #1
    bl {wipe}
1:  pop {{pc}}
""")
    subprocess.run(["arm-none-eabi-as", "-mcpu=cortex-m4", "-mthumb", assembly, "-o", obj], check=True)
    subprocess.run(["arm-none-eabi-ld", obj, "-e", "recursive", "-o", elf], check=True)
    analysis = functions(elf)
    rejected(lambda: deepest("recursive", *analysis), "calls itself")
    rejected(lambda: deepest("indirect", *analysis), "unresolved indirect")
    possible = {"indirect": (1, ("shallow", "stack_store"))}
    assert deepest("indirect", *analysis, indirect=possible)[0] == 16
    assert deepest("stack_store", *analysis)[0] == 12
    assert deepest(wipe, *analysis)[0] == 24 * 4
