"""Run the shared-wallet comparisons with one deliberate fault at a time."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

SIGNER = Path(__file__).resolve().parent.parent

FAULTS = [
    ("no-sorting", "shared_script", [
        ("insert(&mut sorted, i, key)?;", "sorted[i] = key;"),
    ]),
    ("sort-before-derivation", "shared_script", [
        ("    let mut sorted = [[0; 33]; MAX_SIGNERS];",
         "    let mut order = [0, 1, 2, 3, 4];\n"
         "    order[..branch.len()].sort_unstable_by_key(|&i| branch[i].point);\n"
         "    let mut sorted = [[0; 33]; MAX_SIGNERS];"),
        ("branch[i].child(curve, index)?", "branch[order[i]].child(curve, index)?"),
        ("if i == own {", "if order[i] == own {"),
        ("insert(&mut sorted, i, key)?;", "sorted[i] = key;"),
    ]),
    ("threshold-and-count-exchanged", "shared_script", [
        ("bytes[0] = OP_1_MINUS_ONE + required;", "bytes[0] = OP_1_MINUS_ONE + count as u8;"),
        ("bytes[at] = OP_1_MINUS_ONE + count as u8;", "bytes[at] = OP_1_MINUS_ONE + required;"),
    ]),
    ("branch-ignored", "shared_script", [
        ("signers[i].key.child(curve, change as u32)?", "signers[i].key.child(curve, 0)?"),
    ]),
    ("own-key-not-compared", "shared_wallet", [
        ("key.public_key(curve)? != stated.point || ", ""),
    ]),
    ("equal-keys-accepted", "descriptor", [
        ("distinct_from(&signers[..count], &signer.key.point)?;", ""),
    ]),
    ("checksum-ignored", "descriptor", [
        ("check[0] != b'#' || sum[..] != check[1..]", "check[0] != b'#'"),
    ]),
    ("chain-code-not-compared", "shared_wallet", [
        (" || key.chain_code() != stated.chain", ""),
    ]),
    ("change-for-other-list", "shared_review", [
        ("if expected.as_slice() != program", "if kind == INPUT_KEY && expected.as_slice() != program"),
    ]),
    ("script-code-without-length", "digest", [
        ("(&[script.len() as u8], script, &[])", "(&[], script, &[])"),
    ]),
]


def compare(work):
    return subprocess.run(
        ["cargo", "test", "--quiet", "--locked", "--test", "shared"],
        cwd=work / "compare", text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        env={**os.environ, "CARGO_TARGET_DIR": str(work / "target")},
    )


def main(work):
    for crate in ("core", "compare", "curve", "screen"):
        shutil.copytree(SIGNER / crate, work / crate, ignore=shutil.ignore_patterns("target"))
    control = compare(work)
    if control.returncode != 0:
        print("FAIL control", control.stdout)
        return 1

    failed = False
    for name, module, changes in FAULTS:
        path = work / "core/src" / f"{module}.rs"
        original = path.read_text()
        text = original
        for old, new in changes:
            if text.count(old) != 1:
                print(f"FAIL {name}: fault no longer fits")
                failed = True
                break
            text = text.replace(old, new, 1)
        else:
            try:
                path.write_text(text)
                result = compare(work)
            finally:
                path.write_text(original)
            if result.returncode != 0 and "test result: FAILED." in result.stdout:
                print(f"ok   {name}", flush=True)
            else:
                print(f"FAIL {name}\n{result.stdout}", flush=True)
                failed = True
    return int(failed)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="shared-faults-") as directory:
        raise SystemExit(main(Path(directory)))
