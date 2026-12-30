"""Print the registration vector for the disposable regtest wallet using Python's HMAC."""

from hashlib import pbkdf2_hmac
from hmac import digest
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / "compare/data"
WORDS = b"legal winner thank year wave sausage worth useful legal winner thank yellow"
PASSPHRASE = b"TREZOR"
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LABEL = b"Oxivault shared wallet approval v1"
NAME = b"Test shared wallet"

roots = [line.split() for line in (DATA / "shared-regtest.txt").read_bytes().splitlines()
         if not line.startswith(b"#")]
entries = [b"[" + fields[0] + b"/48h/1h/0h/2h]" + fields[1] + b"/<0;1>/*"
           for fields in roots[:3]]
body = b"wsh(sortedmulti(2," + b",".join(entries) + b"))"

seed = pbkdf2_hmac("sha512", WORDS, b"mnemonic" + PASSPHRASE, 2048)
master = digest(b"Bitcoin seed", seed, "sha512")
child = digest(master[32:], b"\0" + master[:32] + bytes.fromhex("ffffffff"), "sha512")
tweak = int.from_bytes(child[:32], "big")
scalar = (int.from_bytes(master[:32], "big") + tweak) % ORDER
assert tweak < ORDER and scalar != 0
key = scalar.to_bytes(32, "big")
message = LABEL + bytes([len(NAME)]) + NAME + body

print(NAME.decode("ascii"))
print(body.decode("ascii"))
print(digest(key, message, "sha512").hex())
