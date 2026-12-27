"""regtest.py SIGNER: the command-line signer with Bitcoin Core on a private regtest chain.

The node runs offline: it listens on loopback only, for this script, and has no peers. It watches the
account that the signer exports, receives coins, makes PSBT files, and must accept what comes back.
"""

import base64, os, pathlib, re, resource, subprocess, sys, tempfile

from node import Node, program

SIGNER = sys.argv[1]
# From the test vectors of BIP-39. Everybody knows these words.
WORDS = "legal winner thank year wave sausage worth useful legal winner thank yellow"
PASSPHRASE = "TREZOR"
COIN = 100_000_000


def signer(arguments, *lines, words=WORDS):
    """Runs the signer. The words go to its standard input and must not come out again."""
    text = "".join(line + "\n" for line in [words, PASSPHRASE, *lines])
    done = subprocess.run([SIGNER, *arguments], input=text, capture_output=True, text=True)
    for output in done.stdout, done.stderr:
        assert not any(word in output.lower().split() for word in ("sausage", "yellow", "trezor"))
    assert "For test coins only" in done.stderr
    return done


def pages(said):
    """The pages that the signer has shown, each as its title and its rows."""
    parts = re.split(r"^Page \d+ of (\d+): ", said, flags=re.M)
    count = int(parts[1])
    shown = [page.strip().splitlines() for page in parts[2::2]]
    return count, [(title, [row.strip() for row in rows]) for title, *rows in shown]


def main(folder):
    node = Node(folder)
    try:
        run(node, folder)
    finally:
        node.process.terminate()
        node.process.wait()


def run(node, folder):
    node("createwallet", "miner")
    mined = node("getnewaddress", wallet="miner")
    node("generatetoaddress", 10, mined)
    # Coins from mining can be spent after 100 more blocks. These go to a script that is just "true".
    mine = lambda blocks: node("generatetodescriptor", blocks, "raw(51)")
    mine(100)

    exported = signer(["descriptor"]).stdout.strip()
    assert node("getdescriptorinfo", exported)["issolvable"]
    # Without private keys, and empty.
    node("createwallet", "watch", True, True)
    request = [{"desc": exported, "active": True, "timestamp": "now", "range": 100}]
    assert all(one["success"] for one in node("importdescriptors", request, wallet="watch"))

    def receive(*amounts):
        coins = []
        for amount in amounts:
            address = node("getnewaddress", "", "bech32", wallet="watch")
            coins.append(node("sendtoaddress", address, f"{amount / COIN:.8f}", wallet="miner"))
        mine(1)
        return {c["txid"]: c for c in node("listunspent", wallet="watch") if c["txid"] in coins}

    def pay(coins, amount, sweep=False, version=0):
        """A PSBT file for a payment from exactly these coins, and the address that is paid. Bitcoin
        Core makes files of version 2 unless it is asked for version 0."""
        shop = node("getnewaddress", "", "bech32", wallet="miner")
        options = {"add_inputs": False, "fee_rate": 5}
        if sweep:
            options["subtractFeeFromOutputs"] = [0]
        inputs = [{"txid": c["txid"], "vout": c["vout"]} for c in coins.values()]
        made = node("walletcreatefundedpsbt", inputs, [{shop: f"{amount / COIN:.8f}"}], 0, options,
                    True, 2, version, wallet="watch")
        assert (made["changepos"] == -1) == sweep
        return base64.b64decode(made["psbt"]), shop

    count = iter(range(100))

    def sign(file, *lines, words=WORDS):
        """Gives the signed file, if there is one, and what the signer says."""
        name = pathlib.Path(folder, f"file{next(count)}")
        source, target = name.with_suffix(".psbt"), name.with_suffix(".signed")
        source.write_bytes(file)
        done = signer(["sign", str(source), str(target)], *lines, words=words)
        assert (done.returncode == 0) == target.exists()
        return target.read_bytes() if target.exists() else None, done.stdout, done.stderr

    def approve(file, words=WORDS):
        """Reads the first page to learn how many there are, and then goes through all of them."""
        signed, said, error = sign(file, words=words)
        assert signed is None and "Rejected" in error, error
        count, first = pages(said)
        assert len(first) == 1
        # Early approvals change nothing.
        signed, said, error = sign(file, *["yes", ""] * (count - 1), "yes", words=words)
        shown = pages(said)[1]
        assert len(shown) == 2 * count - 1 and shown[0:-1:2] == shown[1::2]
        return signed, shown[0::2], error

    def accepted(what, coins, amount, sweep=False):
        file, shop = pay(coins, amount, sweep)
        signed, review, error = approve(file)
        assert signed, error
        outputs = [(title.split(": ")[1], rows) for title, rows in review if title.startswith("Output")]
        [paid] = [rows for kind, rows in outputs if kind == "payment"]
        assert program("".join(paid[1:]).replace(" ", "")) == program(shop), review
        change = [rows for kind, rows in outputs if kind == "change"]
        assert len(change) == len(outputs) - 1 == (0 if sweep else 1), review
        assert all(rows[2].startswith("m/84h/1h/0h/1/") for rows in change), review

        final = node("finalizepsbt", base64.b64encode(signed).decode())
        assert final["complete"]
        [verdict] = node("testmempoolaccept", [final["hex"]])
        assert verdict["allowed"], verdict
        bitcoins = lambda amount: f"{abs(amount):.8f} BTC"
        [sums] = [rows for title, rows in review if title == "Totals"]
        assert sums[4:] == ["Fee", bitcoins(verdict["fees"]["base"])], review
        txid = node("sendrawtransaction", final["hex"])
        mine(1)
        got = node("gettransaction", txid, wallet="miner")
        assert got["confirmations"] == 1
        assert [bitcoins(d["amount"]) for d in got["details"]] == [paid[0]], review
        assert sums[:2] == ["To others", paid[0]], review
        print(f"mined    {what}")

    def refused(what, reason, file, *lines, words=WORDS):
        signed, _, error = sign(file, *lines, words=words)
        assert signed is None and reason in error, error
        print(f"refused  {what}")

    accepted("one input, no change", receive(3 * COIN), 3 * COIN, sweep=True)
    accepted("one input and change", receive(3 * COIN), COIN)
    accepted("three inputs and change", receive(COIN, 2 * COIN, 70_000), 2 * COIN)

    coins = receive(2 * COIN)
    file, _ = pay(coins, COIN)
    [coin] = coins.values()
    script = bytes.fromhex(coin["scriptPubKey"])
    # The output as the file has it: 8 bytes for the amount, the length of the script, the script.
    output = lambda amount: amount.to_bytes(8, "little") + bytes([len(script)]) + script
    honest, false = output(2 * COIN), output(2 * COIN - 50_000)
    # Once in the previous transaction, and once as the output that the input spends.
    assert file.count(honest) == 2
    field = bytes([1, 1, len(honest)])
    refused("a dishonest amount", "The file is not honest: an amount or a script",
            file.replace(field + honest, field + false), "yes")
    refused("the same lie in the previous transaction too",
            "The file is not honest: a previous transaction", file.replace(honest, false), "yes")
    refused("a file of version 2", "Only version 0 is supported", pay(coins, COIN, version=2)[0])
    refused("without a yes", "Rejected", file, "", "", "", "no")
    refused("without an answer", "Rejected", file)
    refused("a yes before the last page", "Rejected", file, "yes", "yes", "yes", "yes")
    other = "abandon " * 11 + "about"
    refused("with the words of another wallet", "An input is not from this wallet", file, "yes",
            words=other)
    signed = approve(file)[0]
    assert signed
    print("signed   the same file without a lie")
    name = os.path.join(folder, "last.psbt")
    pathlib.Path(name).write_bytes(file)
    subprocess.run([sys.executable, pathlib.Path(__file__).with_name("memory.py"), SIGNER, name],
                   check=True)

    # The disk is full after 100 bytes. What is there then must not stay.
    target = pathlib.Path(folder, "half")
    limit = lambda: resource.setrlimit(resource.RLIMIT_FSIZE, (100, 100))
    text = "\n".join([WORDS, PASSPHRASE, *[""] * 10, "yes"])
    # Python ignores the signal that comes with it, and so must the signer.
    half = subprocess.run([SIGNER, "sign", name, str(target)], input=text, capture_output=True,
                          text=True, preexec_fn=limit, restore_signals=False)
    assert half.returncode == 1 and "cannot be written" in half.stderr, half.stderr
    assert not target.exists()
    target.write_bytes(b"mine")
    kept = subprocess.run([SIGNER, "sign", name, str(target)], input=text, capture_output=True, text=True)
    assert kept.returncode == 1 and target.read_bytes() == b"mine"
    print("written  the whole file or nothing, and never over another one")


sys.stdout.reconfigure(line_buffering=True)
with tempfile.TemporaryDirectory(prefix="regtest.") as folder:
    main(folder)
