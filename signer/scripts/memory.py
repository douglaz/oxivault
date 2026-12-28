"""memory.py SIGNER FILE: what of the secrets is left in the signer's memory while it waits for the yes.

Reads the memory of the running program, which Linux allows its parent. Also checks that a terminal does
not show the words, and that it shows again what is typed if the program is stopped before their end. The
words are from the test vectors of BIP-39.
"""

import os, pty, re, signal, struct, subprocess, sys, termios
from pathlib import Path
from taproot import maps

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "journeys" / "disco"))
from wallet import keys

SIGNER, FILE = sys.argv[1:]
WORDS = b"legal winner thank year wave sausage worth useful legal winner thank yellow"
PASSPHRASE = b"TREZOR"


def until(read, mark):
    seen = b""
    while mark not in seen:
        piece = read()
        assert piece, seen
        seen += piece
    return seen


def begin():
    """The signer in a terminal of its own, which the keys can stop, up to the question for the words."""
    screen, terminal = pty.openpty()
    program = subprocess.Popen([SIGNER, "sign", FILE, FILE + ".never"], stdin=terminal, stdout=terminal,
                               stderr=terminal, start_new_session=True,
                               preexec_fn=lambda: os.close(os.open(os.ttyname(0), os.O_RDWR)))
    read = lambda: os.read(screen, 4096)
    shown = until(read, b"Seed words: ")
    return screen, terminal, program, read, shown


def shows_typing(terminal):
    return bool(termios.tcgetattr(terminal)[3] & termios.ECHO)


for stop in signal.SIGINT, signal.SIGQUIT, signal.SIGTERM, signal.SIGHUP:
    screen, terminal, program, _, _ = begin()
    assert not shows_typing(terminal)
    os.write(screen, b"legal winner")
    if stop == signal.SIGINT:
        os.write(screen, b"\x03")
    else:
        program.send_signal(stop)
    assert program.wait(10) == -stop
    assert shows_typing(terminal), stop
    os.close(screen)
    os.close(terminal)
print("a stopped signer leaves the terminal as it was")

screen, terminal, program, read, shown = begin()
os.write(screen, WORDS + b"\n")
shown += until(read, b"or nothing: ")
os.write(screen, PASSPHRASE + b"\n")
while not shown.endswith(b"or b to go back: "):
    shown += until(read, b": ")
    if shown.endswith(b"c to cancel: "):
        os.write(screen, b"\n")
assert b"Fee" in shown and b"sausage" not in shown and PASSPHRASE not in shown, shown
print("a terminal does not show the words")

# The regtest payment has BIP-174 origins for the input and change.
paths = []
for fields in maps(Path(FILE).read_bytes())[1:]:
    for key, value in fields.items():
        if len(key) == 34 and key[0] in (2, 6):
            steps = struct.unpack("<5I", value[4:])
            paths.append("/".join(str(n & 0x7fffffff) + ("h" if n >> 31 else "") for n in steps))
assert len(paths) >= 2
_, seed, pairs = keys(WORDS.decode().split(), PASSPHRASE.decode(), paths)
secrets = {"the words": WORDS[:32], "half of the words": WORDS[40:], "the seed": seed[:32],
           "the seed's end": seed[32:], "the master key": pairs[0][0],
           "the master chain code": pairs[0][1]}
for i, (child, chain) in enumerate(pairs[1:]):
    secrets[f"child key {i}"] = child
    secrets[f"child chain code {i}"] = chain
found = dict.fromkeys(secrets, 0)


def readable(memory, start, end):
    """This part of the memory. The guard pages below the stack of a thread cannot be read by anybody."""
    block = b""
    for page in range(start, end, 4096):
        memory.seek(page)
        try:
            block += memory.read(4096)
        except OSError:
            assert "[stack]" not in line and page < start + 65536, line
            block += bytes(4096)
    return block


with open(f"/proc/{program.pid}/maps") as maps, open(f"/proc/{program.pid}/mem", "rb", 0) as memory:
    for line in maps:
        start, end, rights = re.match(r"(\w+)-(\w+) (\S+)", line).groups()
        if not rights.startswith("rw") or "[v" in line:
            continue
        block = readable(memory, int(start, 16), int(end, 16))
        for name, secret in secrets.items():
            found[name] += block.count(secret)
os.write(screen, b"no\n")
until(read, b"Rejected")
assert program.wait() == 1 and not os.path.exists(FILE + ".never")
print("copies in memory:", ", ".join(f"{name} {count}" for name, count in found.items()))
# The master key has to be there once, for the signatures. This also shows that the search finds things.
assert found["the master key"] == found["the master chain code"] == 1
assert sum(found.values()) == 2, found
