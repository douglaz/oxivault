"""Private-chain payments shared by the CLI and both emulators."""
import base64
from io import BytesIO


def maps(file):
    """The small PSBT maps from Core, preserving field order."""
    stream = BytesIO(file)
    assert stream.read(5) == b"psbt\xff"

    def read():
        n = stream.read(1)[0]
        assert n <= 253
        if n == 253:
            n = int.from_bytes(stream.read(2), "little")
        return stream.read(n)

    result = []
    while stream.tell() < len(file):
        fields = {}
        while key := read():
            assert key not in fields
            fields[key] = read()
        result.append(fields)
    return result


def encode(parts):
    def string(s):
        n = len(s)
        return (bytes([n]) if n < 253 else b"\xfd" + n.to_bytes(2, "little")) + s
    return b"psbt\xff" + b"".join(b"".join(string(k) + string(v) for k, v in m.items()) + b"\0"
                                   for m in parts)


def payments(node, exported, default=False):
    """Import the exported tr account alongside wpkh. Core may omit a
    previous transaction for Taproot. Supply it if any input uses BIP-143."""
    request = [{"desc": exported, "active": True, "timestamp": "now", "range": 100}]
    assert all(r["success"] for r in node("importdescriptors", request, wallet="watch"))
    for name, kinds in [("cardtap-card", "p"), ("codestap-codes", "ppp"), ("cardmix-card", "qp")]:
        txids = []
        for kind in kinds:
            address = node("getnewaddress", "", "bech32m" if kind == "p" else "bech32", wallet="watch")
            assert address.startswith("bcrt1" + kind)
            txids.append(node("sendtoaddress", address, 1, wallet="miner"))
        node("generatetodescriptor", 1, "raw(51)")
        inputs = [{"txid": c["txid"], "vout": c["vout"]} for c in node("listunspent", wallet="watch")
                  if c["txid"] in txids]
        assert len(inputs) == len(kinds)
        shop = node("getnewaddress", "", "bech32m", wallet="miner")
        options = {"add_inputs": False, "fee_rate": 5, "change_type": "bech32m"}
        # The witness substitution check needs the serialized unsigned transaction.
        version = () if default and name != "codestap-codes" else (0,)
        made = node("walletcreatefundedpsbt", inputs, [{shop: len(inputs) - 0.25}], 0, options, True, 2, *version,
                    wallet="watch")
        assert made["changepos"] >= 0
        file = base64.b64decode(made["psbt"])
        parts = maps(file)
        assert encode(parts) == file
        if not version:
            assert parts[0][b"\xfb"] == (2).to_bytes(4, "little")
        if version:
            points = [i["txid"] for i in node("decodepsbt", made["psbt"])["tx"]["vin"]]
        else:
            points = [m[b"\x0e"][::-1].hex() for m in parts[1:1 + len(inputs)]]
        for point, fields in zip(points, parts[1:]):
            if "q" in kinds:
                if b"\0" not in fields:
                    raw = node("gettransaction", point, wallet="miner")["hex"]
                    fields[b"\0"] = bytes.fromhex(raw)
            else:
                fields.pop(b"\0", None)
        yield name, len(inputs), encode(parts), shop


def refusals(single, mixed):
    """Each example changes a field of a payment that both devices sign."""
    def change(parts, index, key, value):
        fields = parts[index].copy()
        if value is None:
            del fields[key]
        else:
            fields[key] = value
        return encode([*parts[:index], fields, *parts[index + 1:]])

    one, both = maps(single), maps(mixed)
    tap = next(i for i in (1, 2) if b"\x17" in both[i])
    legacy = 3 - tap
    own = next(i for i in (2, 3) if b"\x05" in one[i])
    x = one[1][b"\x17"]
    origin = b"\x16" + x
    path = one[1][origin]
    wrong = b"\x42" * 32
    for name, key, value in [
        ("root", b"\x18", wrong),
        ("leaf", b"\x15\xc0" + x, b"\x51\xc0"),
        ("script-sig", b"\x14" + x + wrong, bytes(64)),
        ("hashes", origin, b"\x01" + wrong + path[1:]),
        ("purpose", origin, path[:5] + b"\x54" + path[6:]),
        ("internal", b"\x17", wrong),
        ("no-internal", b"\x17", None),
        ("no-claim", origin, None),
        ("no-coin", b"\x01", None),
        ("script", b"\x01", one[1][b"\x01"][:-32] + wrong),
        ("type", b"\x03", b"\x01\0\0\0"),
        ("anyone", b"\x03", b"\x81\0\0\0"),
        ("short", b"\x03", b"\0"),
        ("signed", b"\x13", bytes(64)),
    ]:
        yield name, change(one, 1, key, value)
    yield "tree", change(one, own, b"\x06", b"\0\xc0\x01\x51")
    yield "out-key", change(one, own, b"\x05", wrong)
    yield "out-no-key", change(one, own, b"\x05", None)
    claim = next(k for k in both[legacy] if k[0] == 6)
    yield "two", change(one, 1, claim, both[legacy][claim])
    yield "no-prev-q", change(both, legacy, b"\0", None)
    yield "no-prev-p", change(both, tap, b"\0", None)
    yield "mixed-lie", change(both, tap, b"\x01", bytes(8) + both[tap][b"\x01"][8:])
