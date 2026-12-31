"""Run the receiving scene with each display fault in a separate build of the simulator."""

import pathlib
import shutil
import subprocess
import tempfile

import sparrow

SIGNER = pathlib.Path(__file__).resolve().parents[1]
STEPS = ["down 3", "enter", "down", "enter", "type 1", "enter", "right", "type q", "shot code",
         "enter", "type i2147483648", "enter"]


def run(source, work, name):
    target = work / "target"
    subprocess.run(["cargo", "build", "--quiet", "--release", "--locked", "--target-dir", target],
                   cwd=source / "simulator", check=True)
    sparrow.SIMULATOR = target / "release/oxivault-signer-simulator"
    _, pictures, said = sparrow.simulator(work, name, STEPS)
    pages = sparrow.shown(said, "Address 0")
    address = lambda title: "".join(next(rows[:4] for t, rows in pages if t == title)).replace(" ", "")
    return address("Address 0"), address("Address 1"), sparrow.codes(pictures / "code.png"), pages[-1]


with tempfile.TemporaryDirectory(prefix="receiving-faults.") as tmp:
    work = pathlib.Path(tmp)
    source = work / "signer"
    for crate in ("buttons", "core", "curve", "screen", "simulator"):
        shutil.copytree(SIGNER / crate, source / crate, ignore=shutil.ignore_patterns("target"))
    previous, address, codes, end = run(source, work, "control")
    assert previous != address and len(address) == 62 and codes == [address]
    assert end[0] == "Address number" and end[1][1] == "Number is too large"
    print("control: full address, matching QR, and the large number stays refused", flush=True)
    for name, file, old, new, failed in [
        ("exchanged groups", "receiving", "for &letter in group {",
         "for &letter in if i < 2 && piece.len() >= 8 { &piece[(1-i)*4..(2-i)*4] } else { group } {",
         lambda r: r[1] != address),
        ("last group cut", "receiving", "self.address.as_bytes().chunks(per_row)",
         "self.address.as_bytes()[..self.address.as_bytes().len()-2].chunks(per_row)",
         lambda r: r[1] != address),
        ("previous address in the QR", "keys", "painter.address(page.address.as_bytes())",
         f'painter.address(b"{previous}")', lambda r: r[1] == address and r[2] == [previous]),
        ("number of 2^31 taken", "keys", "let valid = number <= LAST_INDEX as u64;",
         "let valid = number <= LAST_INDEX as u64 + 1;", lambda r: r[3][0] != end[0]),
    ]:
        path = source / "screen" / "src" / f"{file}.rs"
        original = path.read_text()
        assert original.count(old) == 1, name
        path.write_text(original.replace(old, new))
        try:
            assert failed(run(source, work, name)), f"survived: {name}"
        finally:
            path.write_text(original)
        print(f"caught: {name}", flush=True)
