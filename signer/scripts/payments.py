"""payments.py SIGNER OUT JOURNEY...: payments of Bitcoin Core on a private chain, signed by the emulated
device, and mined.

SIGNER is the command-line signer, whose files the device must equal byte for byte. JOURNEY... is the
start of the command for a journey on the device. The files go there and back in all four ways: on the
card and as QR codes. The codes that the device shows are read from the pictures of its display with ZBar
and joined by the reference implementation of BBQr.
"""

import base64, os, pathlib, subprocess, sys, tempfile, types

from node import Node
from taproot import payments as taproot_payments, refusals

SIGNER, OUT, *JOURNEY = sys.argv[1:]
MK4 = JOURNEY[1] == "go-mk4"
# These have no scanner, or show no codes.
CARD_ONLY = MK4 or JOURNEY[1].endswith("cube/signing.py")
WORDS = "legal winner thank year wave sausage worth useful legal winner thank yellow"
COIN = 100_000_000
# See codes.py.
if not CARD_ONLY:
    sys.modules["pyqrcode"] = types.SimpleNamespace(tables=types.SimpleNamespace(data_capacity={}))
    sys.path.insert(0, os.environ["BBQR"])
    from bbqr import join_qrs


def signer(*arguments, lines=()):
    text = "".join(line + "\n" for line in [WORDS, "TREZOR", *lines])
    return subprocess.run([SIGNER, *arguments], input=text, capture_output=True, text=True, check=True).stdout


def read(picture):
    done = subprocess.run(["zbarimg", "--quiet", "--raw", "-Sdisable", "-Sqrcode.enable", str(picture)],
                          capture_output=True, text=True, check=True)
    return done.stdout.strip()


def main(folder, out):
    node = Node(folder)
    try:
        run(node, out)
    finally:
        node.process.terminate()
        node.process.wait()


def run(node, out):
    node("createwallet", "miner")
    node("generatetoaddress", 10, node("getnewaddress", wallet="miner"))
    mine = lambda blocks: node("generatetodescriptor", blocks, "raw(51)")
    mine(100)
    node("createwallet", "watch", True, True)
    request = [{"desc": signer("descriptor").strip(), "active": True, "timestamp": "now", "range": 100}]
    assert all(one["success"] for one in node("importdescriptors", request, wallet="watch"))

    # The way there and back, the coins, and the amount: all of it leaves no change.
    payments = {"card-card": ([COIN, 2 * COIN], 2 * COIN), "card-codes": ([3 * COIN], COIN),
                "codes-card": ([COIN], COIN), "codes-codes": ([COIN, 2 * COIN, 70_000], 2 * COIN)}
    if CARD_ONLY:
        payments = {"card-card": payments["card-card"]}
    todo = out / "files"
    todo.mkdir(parents=True)
    for name, (amounts, amount) in payments.items():
        coins = []
        for one in amounts:
            address = node("getnewaddress", "", "bech32", wallet="watch")
            coins.append(node("sendtoaddress", address, f"{one / COIN:.8f}", wallet="miner"))
        mine(1)
        inputs = [{"txid": c["txid"], "vout": c["vout"]} for c in node("listunspent", wallet="watch")
                  if c["txid"] in coins]
        assert len(inputs) == len(amounts)
        shop = node("getnewaddress", "", "bech32", wallet="miner")
        options = {"add_inputs": False, "fee_rate": 5}
        if amount == sum(amounts):
            options["subtractFeeFromOutputs"] = [0]
        made = node("walletcreatefundedpsbt", inputs, [{shop: f"{amount / COIN:.8f}"}], 0, options, True, 2, 0,
                    wallet="watch")
        (todo / f"{name}.psbt").write_bytes(base64.b64decode(made["psbt"]))

    counts = {name: len(amounts) for name, (amounts, _) in payments.items()}
    for name, size, file, _ in taproot_payments(node, signer("descriptor", "--taproot").strip()):
        if not CARD_ONLY or name.endswith("-card"):
            (todo / f"{name}.psbt").write_bytes(file)
            counts[name] = size

    bad = todo / "bad"
    bad.mkdir()
    for name, file in refusals((todo / "cardtap-card.psbt").read_bytes(), (todo / "cardmix-card.psbt").read_bytes()):
        (bad / f"{name}.psbt").write_bytes(file)

    # The node waits meanwhile.
    subprocess.run([*JOURNEY, f"payments-{todo}"], check=True)

    device = pathlib.Path(JOURNEY[-1])
    for name in counts:
        if name.endswith("card"):
            saved = [f for f in (device / name).glob("*-signed.psbt")]
            assert len(saved) == 1, saved
            signed, way = saved[0].read_bytes(), "from the card"
        else:
            texts = [read(picture) for picture in sorted((device / name).glob("*-code.png"))]
            kind, signed = join_qrs(texts)
            assert kind == "P"
            way = f"from {len(set(texts))} codes"
        # A page has two lines at least: an empty one goes on, and the last one agrees.
        source, target = todo / f"{name}.psbt", out / f"{name}.signed"
        for pages in range(1, 20):
            text = "\n".join([WORDS, "TREZOR", *[""] * pages, "yes"]) + "\n"
            subprocess.run([SIGNER, "sign", source, target], input=text, capture_output=True, text=True)
            if target.exists():
                break
        assert target.read_bytes() == signed, f"{name}: another file than from the command line"
        final = node("finalizepsbt", base64.b64encode(signed).decode())
        assert final["complete"]
        [verdict] = node("testmempoolaccept", [final["hex"]])
        assert verdict["allowed"], verdict
        txid = node("sendrawtransaction", final["hex"])
        mine(1)
        assert node("gettransaction", txid, wallet="miner")["confirmations"] == 1
        print(f"mined    {name}: {counts[name]} inputs, {len(signed)} bytes {way}")


sys.stdout.reconfigure(line_buffering=True)
with tempfile.TemporaryDirectory(prefix="payments.") as folder:
    main(folder, pathlib.Path(OUT))
