"""regtest.py SIGNER: the command-line signer with Bitcoin Core on a private regtest chain.

The node runs offline: it listens on loopback only, for this script, and has no peers. It watches the
account that the signer exports, receives coins, makes PSBT files, and must accept what comes back.
"""

import base64, os, pathlib, re, resource, subprocess, sys, tempfile

from dice_reference import ROLLS, sentence
from hashlib import sha256
from node import Node, program
from shared_regtest import run_shared
from taproot import encode, maps, payments, refusals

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


def messages(node, folder):
    """The devices compare their files with these two signed test vectors.
    Core must check the signatures, including the explicit Taproot ALL byte."""
    vectors = pathlib.Path(__file__).resolve().parents[1] / "compare/data/message.txt"
    q, signed_q, p, signed_p = map(bytes.fromhex, vectors.read_text().splitlines())
    source = folder / "message.psbt"
    for purpose, request, signed in [(84, q, signed_q), (86, p, signed_p)]:
        source.write_bytes(request)
        target = folder / f"signed-{purpose}.psbt"
        command = ["sign-message", source, target]
        assert signer(["sign", source, target], "yes").returncode and not target.exists()
        done = signer(command, "", "", "", "yes")
        assert done.returncode == 0 and target.read_bytes() == signed, done.stderr
        count, review = pages(done.stdout)
        assert count == 4 and f"m/{purpose}h/1h/0h/1/4" in review[1][1]
        assert "".join(review[2][1]) == "Hello␣World"
        fields = maps(signed)
        coin = fields[1][b"\x01"]
        tag = sha256(b"BIP0322-signed-message").digest()
        commitment = sha256(tag + tag + b"Hello World").digest()
        funding = (bytes(4) + b"\1" + bytes(32) + b"\xff" * 4 + b"\x22\0\x20" + commitment
                   + bytes(4) + b"\1" + coin + bytes(4))
        assert fields[0][b"\0"][5:37] == sha256(sha256(funding).digest()).digest()
        # The same proof, asked for as a payment: without the message, and with what a payment needs.
        payment = maps(request)
        del payment[0][b"\x09"]
        if purpose == 84:
            payment[1][b"\0"] = funding
        else:
            del payment[1][b"\x03"]
        source.write_bytes(encode(payment))
        target.unlink()
        refused = signer(["sign", source, target], "", "", "", "yes")
        assert refused.returncode == 1 and not target.exists()
        assert "is worth nothing" in refused.stderr and "Page" not in refused.stdout
        field = next(reversed(fields[1]))
        value = fields[1][field]
        assert value[-1] == 1
        for changed in (False, True):
            if changed:
                fields[1][field] = value[:15] + bytes([value[15] ^ 1]) + value[16:]
            result = node("finalizepsbt", base64.b64encode(encode(fields)).decode())
            assert result["complete"] != changed
        print(f"verified BIP-322 for purpose {purpose} and rejected a changed signature")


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

    if sys.argv[2:3] == ["--mk4-shared"]:
        run_shared(node, folder, signer, pages, SIGNER, journey=sys.argv[3:])
        return

    messages(node, pathlib.Path(folder))
    exported = signer(["descriptor"]).stdout.strip()
    assert node("getdescriptorinfo", exported)["issolvable"]
    # Without private keys, and empty.
    watch = "watch"
    node("createwallet", watch, True, True)
    request = [{"desc": exported, "active": True, "timestamp": "now", "range": 100}]
    assert all(one["success"] for one in node("importdescriptors", request, wallet=watch))

    def receiving(exported, options):
        first = None
        for index in (0, 1, 19, 1000):
            [external, _] = node("deriveaddresses", exported, [index, index])
            [expected] = external
            shown = signer(["address", *options, "0", str(index)])
            assert shown.returncode == 0, shown.stderr
            text = shown.stdout.strip()
            assert text.startswith("tb1p" if options else "tb1q") and program(text) == program(expected)
            if index == 0:
                first = expected
        for account, index in [("0", "2147483648"), ("2147483648", "0")]:
            bad = signer(["address", *options, account, index])
            assert bad.returncode == 1 and not bad.stdout, bad
            assert "must be below 2147483648" in bad.stderr, bad.stderr
        print(f"derived  {'Taproot' if options else 'SegWit'} receiving indexes 0, 1, 19 and 1000")
        return first

    first_segwit = receiving(exported, [])

    def receive(*amounts):
        coins = []
        for amount in amounts:
            address = node("getnewaddress", "", "bech32", wallet=watch)
            coins.append(node("sendtoaddress", address, f"{amount / COIN:.8f}", wallet="miner"))
        mine(1)
        return {c["txid"]: c for c in node("listunspent", wallet=watch) if c["txid"] in coins}

    def pay(coins, amount, sweep=False, default=False):
        """A PSBT file for a payment from exactly these coins, and the address that is paid. Bitcoin
        Core makes files of version 2 unless it is asked for version 0."""
        shop = node("getnewaddress", "", "bech32", wallet="miner")
        options = {"add_inputs": False, "fee_rate": 5}
        if sweep:
            options["subtractFeeFromOutputs"] = [0]
        inputs = [{"txid": c["txid"], "vout": c["vout"]} for c in coins.values()]
        made = node("walletcreatefundedpsbt", inputs, [{shop: f"{amount / COIN:.8f}"}], 0, options,
                    True, 2, *(() if default else (0,)), wallet=watch)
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

    def accepted(what, coins, amount, sweep=False, words=WORDS):
        file, shop = pay(coins, amount, sweep, default=True)
        assert maps(file)[0][b"\xfb"] == (2).to_bytes(4, "little")
        signed, review, error = approve(file, words=words)
        assert signed, error
        outputs = [(title.split(": ")[1], rows) for title, rows in review if title.startswith("Output")]
        [paid] = [rows for kind, rows in outputs if kind == "payment"]
        assert program("".join(paid[1:]).replace(" ", "")) == program(shop), review
        change = [rows for kind, rows in outputs if kind == "change"]
        assert len(change) == len(outputs) - 1 == (0 if sweep else 1), review
        assert all(rows[2].startswith("m/84h/1h/0h/1/") for rows in change), review

        assert maps(file)[0] == maps(signed)[0]
        combined = node("combinepsbt", [base64.b64encode(f).decode() for f in (file, signed)])
        final = node("finalizepsbt", combined)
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

    first_coins = receive(3 * COIN)
    assert [coin["address"] for coin in first_coins.values()] == [first_segwit]
    accepted("one input from the shown receiving address, no change", first_coins, 3 * COIN, sweep=True)
    accepted("one input and change", receive(3 * COIN), COIN)
    accepted("three inputs and change", receive(COIN, 2 * COIN, 70_000), 2 * COIN)

    # Inputs without scriptSig. Changes the first one, and only in the unsigned transaction.
    def locked(file, lock, sequence, version=2):
        parts = maps(file)
        if b"\xfb" in parts[0] and parts[0][b"\xfb"] == (2).to_bytes(4, "little"):
            parts[0][b"\x02"] = version.to_bytes(4, "little")
            parts[0][b"\x03"] = lock.to_bytes(4, "little")
            parts[1][b"\x10"] = sequence.to_bytes(4, "little")
            return encode(parts)
        tx = bytearray(parts[0][b"\0"])
        assert tx[4] < 0xfd and tx[41] == 0
        tx[:4] = version.to_bytes(4, "little")
        tx[42:46] = sequence.to_bytes(4, "little")
        tx[-4:] = lock.to_bytes(4, "little")
        parts[0][b"\0"] = bytes(tx)
        return encode(parts)

    def delay(review):
        """The number on the page about the age of the coins, which is right before the question."""
        pages = [(i, rows) for i, (title, rows) in enumerate(review) if title == "Age of the coins"]
        assert [i for i, _ in pages] in ([], [len(review) - 2]), review
        return int(pages[0][1][2]) if pages else None

    exported = signer(["descriptor", "--taproot"]).stdout.strip()
    crlf = subprocess.run([SIGNER, "descriptor", "--taproot"],
                          input=f"{WORDS}\r\n{PASSPHRASE}\r\n", text=True,
                          capture_output=True, check=True)
    assert crlf.stdout.strip() == exported
    first_taproot = receiving(exported, ["--taproot"])
    examples = {}
    for name, size, file, shop in payments(node, exported, default=True):
        if name == "cardtap-card":
            [spent] = node("decodepsbt", base64.b64encode(file).decode())["inputs"]
            assert spent["witness_utxo"]["scriptPubKey"]["address"] == first_taproot
            # As BIP-326 has it, but one more than the only confirmation of the coin.
            file = locked(file, 0, 2)
        examples[name] = file
        signed, review, error = approve(file)
        assert signed, error
        [paid] = [rows for title, rows in review if title.endswith(": payment")]
        assert program("".join(paid[1:]).replace(" ", "")) == program(shop), review
        kind = ": yourself" if name == "cardmix-card" else ": change"
        [own] = [rows for title, rows in review if title.endswith(kind)]
        assert any(row.startswith("m/86h/1h/0h/1/") for row in own), review
        if size == 3:
            # Two reviews of the same transaction. In each, understate a different
            # amount. Keep only signatures whose own input was reported honestly.
            joined = maps(signed)
            for lie in (1, 2):
                parts = maps(file)
                spent = parts[lie][b"\x01"]
                assert int.from_bytes(spent[:8], "little") == COIN
                parts[lie][b"\x01"] = (COIN - 100).to_bytes(8, "little") + spent[8:]
                wrong, shown, _ = approve(encode(parts))
                assert wrong and shown != review
                for i in range(1, size + 1):
                    if i != lie:
                        joined[i][b"\x13"] = maps(wrong)[i][b"\x13"]
            forged = node("finalizepsbt", base64.b64encode(encode(joined)).decode())
            assert not forged["complete"]
            # The finalizer already refused. Supply the three witnesses directly
            # and check consensus against the coins on the private chain too.
            def raw(parts):
                tx = parts[0][b"\0"]
                witnesses = b"".join(b"\x01\x40" + m[b"\x13"] for m in parts[1:1 + size])
                return (tx[:4] + b"\x00\x01" + tx[4:-4] + witnesses + tx[-4:]).hex()
            assert raw(maps(signed)) == node("finalizepsbt", base64.b64encode(signed).decode())["hex"]
            [rejected] = node("testmempoolaccept", [raw(joined)])
            assert not rejected["allowed"] and "schnorr" in str(rejected).lower(), rejected
            print("refused  Core rejected the joined signatures from two false totals")
        assert maps(file)[0] == maps(signed)[0]
        combined = node("combinepsbt", [base64.b64encode(f).decode() for f in (file, signed)])
        final = node("finalizepsbt", combined)
        assert final["complete"]
        if name == "cardtap-card":
            assert delay(review) == 2, review
            [coin] = node("decoderawtransaction", final["hex"])["vin"]
            age = lambda: node("gettxout", coin["txid"], coin["vout"])["confirmations"]
            [early] = node("testmempoolaccept", [final["hex"]])
            assert age() == 1 and early["reject-reason"] == "non-BIP68-final", early
            mine(1)
            assert age() == 2
            print("waited   a delay of 2 blocks: too early with 1 confirmation, the same file is good with 2")
        else:
            assert delay(review) is None, review
        [verdict] = node("testmempoolaccept", [final["hex"]])
        assert verdict["allowed"], verdict
        [sums] = [rows for title, rows in review if title == "Totals"]
        assert sums[4:] == ["Fee", f'{verdict["fees"]["base"]:.8f} BTC'], review
        txid = node("sendrawtransaction", final["hex"])
        mine(1)
        assert node("gettransaction", txid, wallet="miner")["confirmations"] == 1
        print(f"mined    {name}, {size} inputs with change")

    for name, bad in refusals(examples["cardtap-card"], examples["cardmix-card"]):
        if name == "signed":
            signed, _, error = approve(bad)
            assert signed is None and "already has a signature" in error, error
        else:
            signed, said, error = sign(bad)
            assert signed is None and not said and "Rejected" not in error, (name, said, error)
        print(f"refused  {name}: {error.splitlines()[-1]}")

    file, _ = pay(receive(2 * COIN), COIN)

    # The network does not wait for version 1, and the page says no more than "may".
    signed, review, error = approve(locked(file, 0, 65_535, version=1))
    assert signed and delay(review) == 65_535, (review, error)
    final = node("finalizepsbt", base64.b64encode(signed).decode())
    assert node("testmempoolaccept", [final["hex"]])[0]["allowed"]
    print("signed   the longest delay, which the network ignores in version 1")
    for version in (1, 2):
        refused(f"relative time, version {version}", "Remove that delay", locked(file, 0, 0x00400001, version))
    refused("absolute time", "Remove the time lock", locked(file, 500_000_000, 0xfffffffe))
    for inactive in (locked(file, 500_000_000, 0xffffffff), locked(file, 0, 0x00400000)):
        signed, review, error = approve(inactive)
        assert signed and all(title != "Block height" for title, _ in review), error
        assert delay(review) is None, review
    height = node("getblockcount") + 3
    signed, review, error = approve(locked(file, height, 0xfffffffd))
    assert signed and review[-2][0] == "Block height" and review[-2][1][3] == str(height), (review, error)
    final = node("finalizepsbt", base64.b64encode(signed).decode())
    assert final["complete"]
    for _ in range(3):
        [verdict] = node("testmempoolaccept", [final["hex"]])
        assert not verdict["allowed"] and verdict["reject-reason"] == "non-final", verdict
        mine(1)
    assert node("getblockcount") == height
    txid = node("sendrawtransaction", final["hex"])
    mine(1)
    assert node("gettransaction", txid, wallet="miner")["confirmations"] == 1
    print(f"mined    shown height {height}, non-final until then, mined in block {height + 1}")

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
    parts = maps(file)
    parts[0][b"\xfb"] = (1).to_bytes(4, "little")
    refused("a file of version 1", "Export version 0 or 2", encode(parts))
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
    memory_check = pathlib.Path(__file__).with_name("memory.py")
    tap_name = pathlib.Path(folder, "tap-memory.psbt")
    tap_name.write_bytes(examples["cardtap-card"])
    for payment in (name, tap_name):
        subprocess.run([sys.executable, memory_check, SIGNER, payment], check=True)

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

    for length, throws_count in [(12, 50), (24, 99)]:
        def dice(text):
            return subprocess.run([SIGNER, "dice", str(length)], input=text, capture_output=True)
        rolls = ROLLS[:throws_count]
        done = dice(rolls + b"\n")
        assert done.returncode == 0 and b"Throwaway comparisons only" in done.stderr
        assert done.stdout.decode().strip().split() == sentence(sha256(rolls).digest()[:length * 4 // 3])
        for refusal in [rolls[:-1], rolls + b"\n1", b"0" + rolls[1:]]:
            invalid = dice(refusal)
            assert invalid.returncode == 1 and not invalid.stdout
        words = done.stdout.decode().strip()
        descriptor = signer(["descriptor"], words=words)
        assert descriptor.returncode == 0
        watch = f"dice-{length}"
        node("createwallet", watch, True, True)
        request = [{"desc": descriptor.stdout.strip(), "active": True, "timestamp": "now", "range": 100}]
        assert all(one["success"] for one in node("importdescriptors", request, wallet=watch))
        accepted(f"{length} words from dice", receive(2 * COIN), COIN, words=words)

    run_shared(node, folder, signer, pages, SIGNER)

sys.stdout.reconfigure(line_buffering=True)
with tempfile.TemporaryDirectory(prefix="regtest.") as folder:
    main(folder)
