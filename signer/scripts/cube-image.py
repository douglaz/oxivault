"""Audit the linked Maix Cube trial's frame sizes and peripheral addresses."""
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


def forbidden(address, literal=False):
    # The SPI3 control registers occupy the first page. An arbitrary
    # word in a string can have the numeric value of an XIP data offset.
    ranges = (range(0x54000000, 0x54001000), *FORBIDDEN[1:]) if literal else FORBIDDEN
    return any(address in block for block in ranges)


def audit(program, llvm):
    sizes = subprocess.check_output([llvm / "llvm-readobj", "--stack-sizes", program], text=True)
    frames = [int(size, 16) for size in re.findall(r"^\s+Size: (0x[0-9A-Fa-f]+)$", sizes, re.M)]
    if not frames or max(frames) > 4096:
        raise ValueError("Trial frame sizes missing or above 4096 bytes")

    text = subprocess.check_output(
        [llvm / "llvm-objdump", "-d", "--no-show-raw-insn", "--print-imm-hex", program], text=True
    )
    for instruction in re.findall(r"\blui\s+\w+,\s+(0x[0-9a-f]+)", text):
        if forbidden(int(instruction, 16) << 12):
            raise ValueError(f"Forbidden peripheral address materialized by lui page {instruction}")
    if "<_start>:" not in text or not re.search(r"\bwfi\b", text):
        raise ValueError("Trial startup or hart park instruction missing")

    for section in (".rodata", ".data"):
        with tempfile.TemporaryDirectory(prefix="cube-audit-") as directory:
            literal = Path(directory) / "literals"
            subprocess.run([llvm / "llvm-objcopy", "-O", "binary", "-j", section, program, literal], check=True)
            data = literal.read_bytes()
        for offset in range(0, len(data) - 3, 4):
            if forbidden(struct.unpack_from("<I", data, offset)[0], literal=True):
                raise ValueError(f"Forbidden peripheral literal in {section} at {offset:#x}")
    print(f"Cube trial frame maximum {max(frames)} bytes. No flash, OTP or UART address found.")


if __name__ == "__main__":
    audit(Path(sys.argv[1]), Path(sys.argv[2]))
