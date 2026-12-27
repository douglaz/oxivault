"""A Bitcoin Core node with a chain of its own, which exists only for one test."""

import json, socket, subprocess


class Node:
    """It listens on loopback only, for the test, and has no peers."""

    def __init__(self, folder):
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            port = s.getsockname()[1]
        self.port = port
        self.where = [f"-datadir={folder}", "-regtest", f"-rpcport={port}"]
        self.process = subprocess.Popen(
            ["bitcoind", *self.where, "-listen=0", "-connect=0", "-networkactive=0", "-dnsseed=0",
             "-fixedseeds=0", "-rpcbind=127.0.0.1", "-rpcallowip=127.0.0.1", "-fallbackfee=0.0001",
             # Nothing here has to survive, so nothing has to wait for the disk.
             "-unsafesqlitesync=1", "-printtoconsole=0"])
        self("getblockchaininfo", wait=True)

    def __call__(self, method, *parameters, wallet=None, wait=False):
        line = ["bitcoin-cli", *self.where, *(["-rpcwait", "-rpcwaittimeout=60"] if wait else []),
                *([f"-rpcwallet={wallet}"] if wallet else []), method,
                *(p if isinstance(p, str) else json.dumps(p) for p in parameters)]
        done = subprocess.run(line, capture_output=True, text=True)
        if done.returncode:
            raise SystemExit(f"{method}: {done.stderr}")
        try:
            return json.loads(done.stdout)
        except json.JSONDecodeError:
            return done.stdout.strip()


def program(address):
    """The witness program in an address, which is the same on every network: the prefix and the
    checksum are left out."""
    return address.split("1", 1)[1][:-6]
