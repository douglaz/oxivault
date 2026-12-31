"""Faults that go into a copy of the sources, and whether a journey notices them."""
from contextlib import contextmanager
from pathlib import Path
import subprocess
import sys

SIGNER = Path(__file__).resolve().parents[2]


def copied(copy, parts):
    copy.mkdir(parents=True)
    packed = subprocess.run(["tar", "-C", SIGNER, "--exclude", "target", "-c", *parts], check=True, capture_output=True)
    subprocess.run(["tar", "-C", copy, "-x"], input=packed.stdout, check=True)
    return copy


@contextmanager
def planted(copy, name, edits):
    """`edits` are the file, what is there and what the fault makes of it, once or more."""
    changed = {}
    for file, old, new in zip(edits[::3], edits[1::3], edits[2::3]):
        path = copy / file
        text = path.read_text()
        changed.setdefault(path, text)
        if text.count(old) != 1:
            sys.exit(f"{name} does not fit {file}")
        path.write_text(text.replace(old, new))
    yield
    for path, text in changed.items():
        path.write_text(text)


def verdict(name, journey, says, done):
    """Whether the journey has failed, and with these words."""
    why = [line for line in done.stderr.splitlines() if line.startswith(("journey.Failure:", "AssertionError:"))]
    caught = done.returncode == 1 and len(why) == 1 and says in why[0]
    print(f"{name}: {'caught' if caught else 'NOT CAUGHT'} by {journey}: {why[0][:160] if why else done.stdout[-300:]}",
          flush=True)
    return caught


def named(faults, names):
    """All faults, or those with these names."""
    unknown = set(names) - {fault[0] for fault in faults}
    if unknown:
        raise SystemExit(f"Unknown faults: {sorted(unknown)}")
    return [fault for fault in faults if not names or fault[0] in names]
