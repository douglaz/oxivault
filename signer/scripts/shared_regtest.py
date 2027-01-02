"""Shared SegWit v0 payments with Bitcoin Core holding the test cosigner keys."""

import base64
import os
import re
from pathlib import Path
import subprocess
import sys

from node import program
from taproot import encode, maps

def run_shared(node, folder, signer, pages, executable, journey=None):
    data = Path(__file__).resolve().parent.parent / "compare/data/shared-regtest.txt"
    roots = [line.split() for line in data.read_text().splitlines() if not line.startswith("#")]
    own, *others = roots

    def expression(fingerprint, key):
        return f"[{fingerprint}/48h/1h/0h/2h]{key}/<0;1>/*"

    own_key = expression(*own)
    cosigners = [(expression(fp, public), expression(fp, private)) for fp, public, private in others]

    def desc(body):
        return body + "#" + node("getdescriptorinfo", body)["checksum"]

    cases = [(2, 3, False)] if journey else [(2, 2, True), (2, 3, False), (3, 5, False)]
    for required, count, ours_first in cases:
        print(f"shared   {required} of {count}, signer {'first' if ours_first else 'last'}")
        label = f"shared-{required}-{count}"
        watch = label + "-watch"
        cosigner = label + "-cosign"
        node("createwallet", watch, True, True)
        node("createwallet", cosigner, False, True)
        public_keys = [own_key, *(public for public, _ in cosigners[:count - 1])]
        signing_keys = [own_key, *(private if i < required - 1 else public
                              for i, (public, private) in enumerate(cosigners[:count - 1]))]
        body = "wsh(sortedmulti(" + str(required) + "," + ",".join(public_keys) + "))"
        private = "wsh(sortedmulti(" + str(required) + "," + ",".join(signing_keys) + "))"
        descriptor = desc(body)
        for wallet, expression in [(watch, descriptor), (cosigner, desc(private))]:
            options = [{"desc": expression, "active": False, "range": [0, 10], "timestamp": "now"}]
            result = node("importdescriptors", options, wallet=wallet)
            assert all(d["success"] for d in result), [
                (wallet, d.get("error", {}).get("code"),
                 re.sub(r"[tx]prv[A-Za-z0-9]+", "[test private key]",
                                      d.get("error", {}).get("message", "")))
                for d in result if not d["success"]
            ]
        state = Path(folder, label + ".wallet")
        state.write_text(descriptor + "\n")
        consent = [""] * (count + 1 + int(required == count)) + ["yes"]
        received = node("deriveaddresses", descriptor, [0, 0])
        external, change = (addresses[0] for addresses in received)
        own_address = signer(["shared-address", str(state), "0"], *consent)
        assert own_address.returncode == 0, own_address.stderr
        assert program(own_address.stdout.strip()) == program(external)
        assert own_address.stderr.count("Signer ") == count

        txid = node("sendtoaddress", external, 1, wallet="miner")
        node("generatetodescriptor", 1, "raw(51)")
        coin = next(c for c in node("listunspent", wallet=watch) if c["txid"] == txid)
        to = node("getnewaddress", "", "bech32", wallet="miner")
        funded = node("walletcreatefundedpsbt", [{"txid": txid, "vout": coin["vout"]}],
                      [{to: 0.2}], 0, {"add_inputs": False, "changeAddress": change, "fee_rate": 5},
                      True, 2, wallet=watch)["psbt"]
        part = node("walletprocesspsbt", funded, True, "ALL", True, False, wallet=cosigner)["psbt"]
        original = base64.b64decode(funded if ours_first else part)
        rows = maps(original)
        assert rows[0][b"\xfb"] == (2).to_bytes(4, "little")
        assert b"\0" in rows[1] and b"\x05" in rows[1]
        assert sum(key[0] == 2 for key in rows[1]) == (0 if ours_first else required - 1)

        source, target = state.with_suffix(".psbt"), state.with_suffix(".signed")
        source.write_bytes(original)
        args = ["sign", "--shared", str(state), str(source), str(target)]
        first = signer(args, *consent)
        assert first.returncode == 1 and not target.exists() and "Rejected" in first.stderr, first.stderr
        page_count, _ = pages(first.stdout)
        signed = signer(args, *consent, *[""] * (page_count - 1), "yes")
        assert signed.returncode == 0, signed.stderr
        journey_files = Path(folder, "shared") if journey else os.environ.get("SHARED_JOURNEY_FILES")
        if journey_files and (required, count) == (2, 3):
            evidence = Path(journey_files)
            evidence.mkdir(parents=True, exist_ok=True)
            (evidence / "list.wallet").write_text(descriptor)
            # The same list as Sparrow exports it.
            branches = [desc(body.replace("<0;1>", branch)) for branch in "01"]
            (evidence / "sparrow.wallet").write_text("\n".join([
                "# Receive and change descriptor:", descriptor, "",
                "# Receive descriptor:", branches[0], "",
                "# Change descriptor:", branches[1], ""]))
            changed = body.replace(public_keys[2], cosigners[2][0], 1)
            (evidence / "changed.wallet").write_text(desc(changed))
            (evidence / "all-required.wallet").write_text(desc(body.replace("sortedmulti(2,", "sortedmulti(3,", 1)))
            wrong_key = body.replace("/48h/1h/0h/2h]", "/48h/1h/1h/2h]", 1)
            (evidence / "wrong-key.wallet").write_text(desc(wrong_key))
            (evidence / "address.txt").write_text(own_address.stdout.strip())
            (evidence / "last.psbt").write_bytes(original)
            (evidence / "last.signed").write_bytes(target.read_bytes())
            first_file = state.with_suffix(".first")
            first_signed = state.with_suffix(".first-signed")
            first_file.write_bytes(base64.b64decode(funded))
            first_args = ["sign", "--shared", str(state), str(first_file), str(first_signed)]
            unsigned = signer(first_args, *consent, *[""] * (page_count - 1), "yes")
            assert unsigned.returncode == 0, unsigned.stderr
            (evidence / "first.psbt").write_bytes(first_file.read_bytes())
            (evidence / "first.signed").write_bytes(first_signed.read_bytes())
        added = maps(target.read_bytes())
        assert added[0] == rows[0] and added[2:] == rows[2:]
        assert all(added[1][key] == value for key, value in rows[1].items())
        (new,) = [key for key in added[1] if key not in rows[1]]
        assert new[0] == 2
        assert max(map(len, added)) <= 40
        signed_bytes = target.read_bytes()
        if journey:
            env = dict(os.environ, SHARED_JOURNEY_FILES=str(journey_files))
            subprocess.run([*journey, "shared"], env=env, check=True)
            signed_bytes = (Path(journey[-1]) / "last-signed.psbt").read_bytes()
            assert signed_bytes == target.read_bytes()
        combined = node("combinepsbt", [part, base64.b64encode(signed_bytes).decode()])
        final = node("finalizepsbt", combined)
        assert final["complete"]
        [verdict] = node("testmempoolaccept", [final["hex"]])
        assert verdict["allowed"], verdict
        payment = node("sendrawtransaction", final["hex"])
        block, = node("generatetodescriptor", 1, "raw(51)")
        assert payment in node("getblock", block)["tx"]
        if journey:
            print(f"mined    Mk4 shared payment {payment}")
            return

        original_file = state.with_suffix(".original")
        original_file.write_bytes(original)
        if count == 2:
            subprocess.run([sys.executable, Path(__file__).with_name("memory.py"),
                            executable, original_file, state], check=True)
        invalid = signer(["sign", str(original_file), str(target)])
        assert invalid.returncode == 1 and "shared wallet" in invalid.stderr
        for field, reason in [(b"\0", "previous transaction"), (b"\x05", "witness script")]:
            bad = [dict(m) for m in rows]
            del bad[1][field]
            source.write_bytes(encode(bad))
            refused = signer(args, *consent)
            assert refused.returncode == 1 and reason in refused.stderr, refused.stderr
        print(f"mined    {required} of {count}, maximum PSBT map fields {max(map(len, added))}")
