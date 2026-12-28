"""The BIP-340 examples must catch a missing parity check in the C verifier."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as directory:
    copy = Path(directory)
    for name in ("core", "compare"):
        (copy / name).symlink_to(root / name)
    crate = copy / "curve"
    shutil.copytree(root / "curve", crate, ignore=shutil.ignore_patterns("target"))
    verifier = crate / "src/schnorr.c"
    code = verifier.read_text()
    check = "(affine[63] & 1) == 0 && "
    if code.count(check) != 1:
        raise SystemExit("the parity fault no longer fits")
    verifier.write_text(code.replace(check, ""))
    run = subprocess.run(["cargo", "test", "--locked", "--target-dir", copy / "target", "--lib", "official_schnorr"],
                         cwd=crate, capture_output=True, text=True)
    if run.returncode != 101 or "failed: vector 6" not in run.stdout:
        raise SystemExit("expected a failure on odd R\n" + run.stdout + run.stderr)
    print("official schnorr parity fault caught by vector 6")
