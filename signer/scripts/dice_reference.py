"""Independent dice calculation for the disposable fixtures used by the journeys."""
from hashlib import sha256
from pathlib import Path
import re

SIGNER = Path(__file__).resolve().parents[1]
ROLLS = (SIGNER / "compare/data/dice.txt").read_bytes().rstrip(b"\n")
WORDS = " ".join(re.findall(
    r'^  "([a-z ]+)"', (SIGNER / "proofs/OxivaultSigner/Spec/WordList.lean").read_text(), re.M
)).split()
assert len(WORDS) == 2048


def sentence(entropy):
    bits = len(entropy) * 8
    check = bits // 32
    combined = (int.from_bytes(entropy, "big") << check) | (sha256(entropy).digest()[0] >> (8 - check))
    return [WORDS[(combined >> offset) & 2047] for offset in range(bits + check - 11, -1, -11)]
