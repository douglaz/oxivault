"""cube-image.py PROGRAM.elf LLVM: checks an image for the Maix Cube.

- No stack frame is above 4 KB, but for the verifier of HACL*, whose files are used as they are.
- No variable is in the image: all of them begin with zeros, which the start writes.
- Nothing uses the registers for floating point, which nobody wipes.
- There is no address of the flash, of the OTP or of a serial port.
"""
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

FORBIDDEN = (
    range(0x54000000, 0x55000000),  # SPI3 and its flash window
    range(0x50420000, 0x50430000),  # OTP
    range(0x38000000, 0x38001000),  # UARTHS
    range(0x50210000, 0x50240000),  # UART1–3
)

FONTS = [path.read_bytes() for path in (Path(__file__).resolve().parents[1] / "screen/font").glob("*.bin")]


def forbidden(address, literal=False):
    # The SPI3 control registers occupy the first page. An arbitrary
    # word in a string can have the numeric value of an XIP data offset.
    ranges = (range(0x54000000, 0x54001000), *FORBIDDEN[1:]) if literal else FORBIDDEN
    return any(address in block for block in ranges)


# The verifier, with all that the compiler puts into it.
HACL = {"Hacl_K256_ECDSA_ecdsa_verify_hashed_msg": 6000}


def audit(program, llvm):
    name = program.stem
    sizes = subprocess.check_output([llvm / "llvm-readobj", "--stack-sizes", program], text=True)
    frames = {function: int(size, 16) for function, size in
              re.findall(r"^\s+Functions: \[(.*)\]\n\s+Size: (0x[0-9A-Fa-f]+)$", sizes, re.M)}
    if not frames or any(size > HACL.get(function, 4096) for function, size in frames.items()):
        raise ValueError(f"Frame sizes missing or too large: {sorted(frames.items(), key=lambda f: -f[1])[:3]}")
    if (name == "signer") != (HACL.keys() <= frames.keys()):
        raise ValueError("The verifier's frame is not measured")
    symbols = subprocess.check_output([llvm / "llvm-nm", program], text=True)
    if re.search(r" [dD] ", symbols):
        raise ValueError(f"Variables in the image: {re.findall(r'.* [dD] .*', symbols)}")

    text = subprocess.check_output(
        [llvm / "llvm-objdump", "-d", "--no-show-raw-insn", "--print-imm-hex", program], text=True
    )
    for instruction in re.findall(r"\blui\s+\w+,\s+(0x[0-9a-f]+)", text):
        if forbidden(int(instruction, 16) << 12):
            raise ValueError(f"Forbidden peripheral address materialized by lui page {instruction}")
    if re.search(r"^\s*[0-9a-f]+:\s+(c\.)?f(?!ence)\w", text, re.M):
        raise ValueError("Floating point")
    if "<_start>:" not in text or not re.search(r"\bwfi\b", text):
        raise ValueError("Startup or hart park instruction missing")

    for section in (".rodata", ".data"):
        with tempfile.TemporaryDirectory(prefix="cube-audit-") as directory:
            literal = Path(directory) / "literals"
            subprocess.run([llvm / "llvm-objcopy", "-O", "binary", "-j", section, program, literal], check=True)
            data = literal.read_bytes()
        # The dots of a letter can be any number.
        for font in FONTS:
            data = data.replace(font, bytes(len(font)))
        for offset in range(0, len(data) - 3, 4):
            if forbidden(struct.unpack_from("<I", data, offset)[0], literal=True):
                raise ValueError(f"Forbidden peripheral literal in {section} at {offset:#x}")
    largest = max(size for function, size in frames.items() if function not in HACL)
    print(f"{name}: largest frame {largest} bytes, no address of the flash, the OTP or a serial port")


if __name__ == "__main__":
    audit(Path(sys.argv[1]), Path(sys.argv[2]))
