"""sparrow.py SIMULATOR [PICTURES [shared]]: Sparrow and the simulated signer make payments on a private chain.

Sparrow runs with its window on a display that nobody sees, and this script uses the mouse and the
keyboard as a user would. It imports the account that the simulator exports, receives coins, makes a
payment, saves it, gets it back signed and broadcasts it. A second payment goes as QR codes: ZBar reads
them from Sparrow's window for the simulator. There is no camera for the way back, so Sparrow's own
decoder gets what ZBar reads from the simulator's pictures, and the window loads the result as a file.

Against fee sniping Sparrow gives a Taproot payment either a lock height or, as BIP-326 says, one input a delay in
blocks. A coin is tossed for each payment. So payments go on until both kinds were shown, signed and mined.

Everything runs in a network of its own that leads nowhere: see window.sh.
"""

import base64, json, os, pathlib, re, shutil, socket, subprocess, sys, tempfile, time

from dice_reference import ROLLS, sentence
from hashlib import sha256
from node import Node, program
from taproot import maps
from screen import Display

SIMULATOR = None
PICTURES = None
# From the test vectors of BIP-39. The receiving faults use these words.
WORDS = "legal winner thank year wave sausage worth useful legal winner thank yellow".split()
UNLOCK = ["enter", "enter", *[step for word in WORDS for step in (f"type {word}", "enter")], "enter", "enter"]


def dice_unlock(length):
    """Creates the words in the simulator and retypes the independent calculation."""
    rolls = ROLLS[:50 if length == 12 else 99]
    words = sentence(sha256(rolls).digest()[:length * 4 // 3])
    choice = ["down"] if length == 24 else []
    return ["enter", "down 2", "enter", *choice, "enter", f"type {rolls.decode()}", "enter", "enter",
            *(["down"] * (length // 6 - 1)), "enter",
            *[step for word in words for step in (f"type {word}", "enter")],
            # After the last word: no drawing of their code, and no passphrase.
            "enter", "down", "enter", "enter"]


def simulator(folder, name, steps, *files):
    """Runs a script with these files on the card. Gives the card and the pictures."""
    card, frames = folder / name / "card", folder / name / "frames"
    card.mkdir(parents=True)
    for file in files:
        shutil.copy(file, card)
    script = folder / name / "script"
    script.write_text("\n".join([*UNLOCK, *steps]) + "\n")
    said = subprocess.run([SIMULATOR, card, script, frames], check=True, capture_output=True,
                          text=True).stdout
    return card, frames, said


def codes(picture):
    done = subprocess.run(["zbarimg", "--quiet", "--raw", "-Sdisable", "-Sqrcode.enable",
                           str(picture)], capture_output=True, text=True)
    return done.stdout.split()


class Sparrow:
    def __init__(self, folder, display, node):
        self.folder, self.display, self.shots = folder, display, 0
        home = folder / "home"
        settings = home / "sparrow/regtest"
        settings.mkdir(parents=True)
        (settings / "config").write_text(json.dumps({
            "mode": "ONLINE", "serverType": "BITCOIN_CORE", "coreAuthType": "COOKIE",
            "coreServer": f"http://127.0.0.1:{node.port}", "coreDataDir": str(folder / "node"),
            "feeRatesSource": "MINIMUM", "exchangeSource": "NONE", "checkNewVersions": False,
            "bitcoinUnit": "BTC", "notifyNewTransactions": False, "loadRecentWallets": False, "theme": "LIGHT",
            # As if the user had chosen this once below a QR code.
            "qrEncoding": "BBQR"}))
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            self.port = s.getsockname()[1]
        started = pathlib.Path(os.environ["SPARROW"], "bin/sparrow-desktop")
        java = pathlib.Path(re.search(r"(/nix/store/\S+/bin)/java ", started.read_text())[1])
        module = "com.sparrowwallet.sparrow/com.sparrowwallet.sparrow.io.bbqr=ALL-UNNAMED"
        modules = re.search(r"--module-path (\S+)", started.read_text())[1]
        classes = folder / "eyes"
        subprocess.run([java / "javac", "-nowarn", "-d", classes, "--module-path", modules,
                        "--add-modules", "com.sparrowwallet.sparrow", "--add-exports", module,
                        pathlib.Path(__file__).with_name("Eyes.java")], check=True)
        (folder / "manifest").write_text("Premain-Class: Eyes\n")
        subprocess.run([java / "jar", "cfm", folder / "eyes.jar", folder / "manifest", "-C", classes,
                        "."], check=True)
        env = display.env | {
            "HOME": str(home), "XDG_CONFIG_HOME": f"{home}/.config", "XDG_CACHE_HOME": f"{home}/.cache",
            "XDG_DATA_HOME": f"{home}/.local/share", "XDG_STATE_HOME": f"{home}/.local/state",
            # No memory of files, and no hardware.
            "GTK_USE_PORTAL": "0", "GIO_USE_VFS": "local",
            "JDK_JAVA_OPTIONS": f"-Duser.home={home} -Djava.io.tmpdir={folder} "
                                f"-Djavafx.cachedir={home}/javafx -Dprism.order=sw "
                                f"-javaagent:{folder}/eyes.jar={self.port} --add-exports={module}"}
        self.log = open(folder / "sparrow.log", "wb")
        self.process = subprocess.Popen([started, "-n", "regtest", "-d", home / "sparrow"], env=env,
                                        stdout=self.log, stderr=subprocess.STDOUT)

    def ask(self, question):
        try:
            with socket.create_connection(("127.0.0.1", self.port), 15) as s:
                s.sendall(question.encode())
                s.shutdown(socket.SHUT_WR)
                return b"".join(iter(lambda: s.recv(65536), b"")).decode()
        except ConnectionError:
            return ""

    def fail(self, what):
        place = PICTURES or pathlib.Path(".")
        self.display.picture(place / "sparrow-failed.png")
        (place / "sparrow-failed.txt").write_text(self.ask("dump"))
        raise SystemExit(f"Sparrow: {what}\n" + (self.folder / "sparrow.log").read_text()[-3000:])

    def see(self, name, seconds=30, good=lambda text: True):
        """Waits until this control is there with a good text. Gives its place and text."""
        end = time.time() + seconds
        while time.time() < end:
            if self.process.poll() is not None:
                self.fail("it has ended")
            if found := self.ask("find " + name):
                x, y, text = found.split(" ", 2)
                if good(text):
                    return int(x), int(y), text
            time.sleep(0.1)
        self.fail(f"no {name}")

    def click(self, name, **options):
        """Clicks when the control has stopped moving."""
        x, y, _ = self.see(name, **options)
        while True:
            time.sleep(0.2)
            now = self.see(name, **options)
            if now[:2] == (x, y):
                break
            x, y, _ = now
        # As slow as a hand: the window has to notice each step.
        for step in ("mousemove", x, y), ("mousedown", 1), ("mouseup", 1):
            self.display.tool(*step)
            time.sleep(0.1)

    def type(self, text):
        self.display.tool("type", "--delay", 15, text)

    def key(self, *keys):
        self.display.tool("key", *keys)

    def enter(self, name, text):
        self.click(name)
        self.key("ctrl+a")
        self.type(text)

    def file(self, title, path):
        """The dialog for a file belongs to GTK, where the finder sees nothing. A path can be typed."""
        for _ in range(4):
            window = self.display.find(title, 20)
            self.display.tool("windowactivate", "--sync", window)
            # The field for it has to be open before the first letter.
            self.key("ctrl+l")
            time.sleep(1)
            self.key("ctrl+a")
            self.type(str(path))
            time.sleep(0.5)
            self.key("Return")
            end = time.time() + 5
            while time.time() < end:
                if window not in self.display.windows(title):
                    return
                time.sleep(0.1)
            # A letter was lost, and a message says that there is no such file.
            self.key("Return")
        self.fail(f"the dialog {title} stays")

    def scroll(self, name, lowest):
        """Turns the wheel until this control is no lower than that."""
        self.see(name)
        x, y = self.display.size
        self.display.tool("mousemove", x // 2, y // 2)
        for _ in range(100):
            if self.see(name)[1] < lowest:
                return
            self.display.tool("click", 5)
        self.fail(f"cannot scroll to {name}")

    def codes(self, folder):
        """Reads all QR codes that the window shows one after the other, and closes the window."""
        self.see("BBQr")
        found, end = set(), time.time() + 30
        while not found or len(found) < int(min(found)[4:6], 36):
            if time.time() > end:
                self.fail("the codes cannot be read")
            self.display.picture(folder / "codes.png")
            found |= {text for text in codes(folder / "codes.png") if text.startswith("B$")}
        self.click("Close")
        return sorted(found, reverse=True)

    def shot(self, name):
        if PICTURES:
            self.shots += 1
            time.sleep(0.5)
            self.display.picture(PICTURES / f"sparrow-{self.shots}-{name}.png")

    def close(self):
        self.process.terminate()
        self.process.wait(30)
        self.log.close()


def main(folder, display, taproot, shared=False):
    (folder / "node").mkdir()
    node = Node(folder / "node")
    sparrow = None
    try:
        node("createwallet", "miner")
        mined = node("getnewaddress", wallet="miner")
        node("generatetoaddress", 10, mined)
        node("generatetodescriptor", 100, "raw(51)")
        sparrow = Sparrow(folder, display, node)
        run(folder, node, sparrow, taproot, shared)
    finally:
        if sparrow:
            sparrow.close()
        node.process.terminate()
        node.process.wait()


def shown(said, start):
    """The text of the pictures from the first one with this title on."""
    lines = [line.split(" ", 1)[1].split(" | ") for line in said.splitlines()]
    first = next((i for i, line in enumerate(lines) if line[0].startswith(start)), None)
    assert first is not None, said
    return [(title, [row.strip() for row in rows.split(" / ")]) for title, rows, *_ in lines[first:]]


def signed_by_simulator(folder, name, load, file, amount, shop, node, *other_files):
    """Reads through the pages and signs. Gives the signed file, the texts of its codes, and whether the payment has
    a lock height and a delay."""
    card, frames, said = simulator(folder, name, [*load, "enter 9", "type y", "enter", "enter", "down",
                                                  "enter", "tick 20"], file, *other_files)
    pages = shown(said, "Output 1")
    [(_, rows)] = [page for page in pages if page[0].endswith(": payment")]
    assert rows[0] == f"{amount:.8f} BTC", rows
    assert program("".join(rows[1:]).replace(" ", "")) == program(shop), rows
    assert any(title.endswith(": change") for title, _ in pages)
    [signed] = card.glob("*-signed.psbt")
    # A lock has its page exactly if the file has the lock, with the same number.
    tx = node("decodepsbt", base64.b64encode(signed.read_bytes()).decode())["tx"]
    sequences = [i["sequence"] for i in tx["vin"]]
    height = tx["locktime"] if min(sequences) < 0xffffffff else 0
    delay = max(0 if s >> 31 or s >> 22 & 1 else s & 0xffff for s in sequences)
    review = pages[:[title for title, _ in pages].index("Sign this transaction?")]
    for title, row, number in ("Block height", 3, height), ("Age of the coins", 2, delay):
        assert [rows[row] for t, rows in review if t == title] == ([str(number)] if number else []), (review, tx)
    pictures = [frames / f"{line[:4]}.png" for line in said.splitlines() if "(QR code)" in line]
    return signed, sorted({text for picture in pictures for text in codes(picture)}), (height > 0, delay > 0)


def shared_cosigners(folder, node, key):
    """The coordinator has the device's export and two disposable cosigners. Core holds one."""
    source = pathlib.Path(__file__).resolve().parents[1] / "compare/data/shared-regtest.txt"
    _, first, second, *_ = [line.split() for line in source.read_text().splitlines() if not line.startswith("#")]

    def descriptor(keys):
        body = "wsh(sortedmulti(2," + ",".join(key + "/<0;1>/*" for key in keys) + "))"
        return body + "#" + node("getdescriptorinfo", body)["checksum"]

    def entry(account, private=False):
        return f"[{account[0]}/48h/1h/0h/2h]{account[2 if private else 1]}"

    public = folder / "shared.txt"
    public.write_text(descriptor([key, entry(first), entry(second)]))
    node("createwallet", "cosigner", False, True)
    record = {"desc": descriptor([key, entry(first, private=True), entry(second)]),
              "active": False, "range": [0, 20], "timestamp": "now"}
    assert node("importdescriptors", [record], wallet="cosigner")[0]["success"]
    return public


def prove_address(folder, sparrow, address):
    """Both transports start in Sparrow's dialog. Read the result QR from pixels."""
    def menu(item):
        x, y, _ = sparrow.see("Sign by QR")
        sparrow.display.tool("mousemove", x + 53, y, "click", 1)
        sparrow.click(item)

    def decode(parts):
        return base64.b64decode(sparrow.ask("decode " + " ".join(parts)))

    for source in ("card", "codes"):
        sparrow.key("ctrl+m")
        sparrow.see("BIP322 (Simple)")
        sparrow.type(address)
        sparrow.key("Tab")
        sparrow.type("Hello World")
        sparrow.click("BIP322 (Simple)")
        if source == "card":
            menu("Sign by File...")
            request = folder / "message.psbt"
            sparrow.file("Save PSBT File", request)
            steps = ["enter 2"]
        else:
            sparrow.click("Sign by QR")
            parts = sparrow.codes(folder)
            assert decode(parts) == (folder / "message.psbt").read_bytes()
            request = folder / "message-qr"
            request.write_text("\n".join(parts))
            steps = ["down", "enter", "scan message-qr"]
        card, frames, said = simulator(folder, "message-" + source, [
            *steps, "enter 3", "type y", "enter 2", "down", "enter", "tick 10"], request)
        review = shown(said, "Sign a message")[:4]
        assert program("".join(review[1][1][:4]).replace(" ", "")) == program(address), review
        assert "".join(review[2][1]) == "Hello␣World", review
        assert review[3][0] == "Sign this message?", review
        [signed] = card.glob("*-signed.psbt")
        if source == "codes":
            pictures = [frames / f"{line[:4]}.png" for line in said.splitlines() if "(QR code)" in line]
            result = decode(sorted({text for picture in pictures for text in codes(picture)}))
            # Sparrow serializes the partial signature before the origin on the way back.
            assert result and maps(result) == maps(signed.read_bytes()), (result.hex(), said)
            signed = folder / "message-back.psbt"
            signed.write_bytes(result)
        menu("Load Signed File...")
        sparrow.file("Open Signed File", signed)
        sparrow.click("Verify")
        sparrow.see("Verification Succeeded")
        sparrow.shot("verified-" + source)
        sparrow.click("OK")
        sparrow.click("Done")
        print(f"verified   BIP-322 simple for {address[:6]} by {source}")


def run(folder, node, sparrow, taproot, shared=False):
    # ---- Import ----
    choice = ["down"] if taproot else []
    export_steps = (["down 7", "enter", "down 2", "enter 4"] if shared
                    else ["down 2", "enter", *choice, "enter 4"])
    card, frames, _ = simulator(folder, "export", [*export_steps, "down", "enter", "shot code"])
    [export] = card.glob("*.txt")
    key = export.read_text()
    assert key.startswith("[" if shared else "tr(" if taproot else "wpkh(")
    if shared:
        export = shared_cosigners(folder, node, key)
    sparrow.click("File", seconds=90)
    sparrow.click("Import Wallet...")
    sparrow.scroll("Import File...|Output Descriptor", 600)
    sparrow.click("Import File...|Output Descriptor")
    sparrow.file("Open Bitcoin Core File", export)
    sparrow.click("Has existing transactions starting from")
    sparrow.click("Create Wallet")
    sparrow.click("No Password")
    sparrow.click("Receive", seconds=60)
    address = sparrow.see("#address", good=lambda text: text.startswith("bcrt1"))[2]
    sparrow.shot("receive")
    [receiving, _] = node("deriveaddresses", export.read_text(), [0, 0])
    assert [address] == receiving
    print("imported   the account's file; Bitcoin Core derives the same address")
    done = subprocess.run(["zbarimg", "--quiet", "--raw", str(frames / "code.png")], check=True,
                          capture_output=True, text=True)
    assert done.stdout.strip() == key
    print("read       the same text from the picture of the account's QR code")

    if shared:
        # The signer reads the list from the file that Sparrow writes, as it is.
        listed = folder / "sparrow-list.txt"
        sparrow.click("File")
        sparrow.click("Export Wallet...")
        sparrow.scroll("Export File...|Output Descriptor", 600)
        sparrow.click("Export File...|Output Descriptor")
        sparrow.file("Export Bitcoin Core File", listed)
        # Sparrow closes its window when the file is written.
        end = time.time() + 30
        while sparrow.ask("find Export File...|Output Descriptor"):
            if time.time() > end:
                sparrow.fail("the list was not exported")
            time.sleep(0.1)
        assert listed.read_text().count("wsh(") == 3, listed.read_text()
        print("exported   the list of signers from Sparrow, with its comments and three descriptors")

    # ---- Receive ----
    open_shared = ["down 7", "enter 3", "enter 10", "type y"] if shared else []
    receive = ["down", "enter"] if shared else ["down 3", "enter", *choice, "enter 2"]
    _, frames, said = simulator(folder, "receiving", [*open_shared, *receive, "type q", "shot code"],
                                *([listed] if shared else []))
    page = shown(said, "Address 0")
    assert page[0][0] == "Address 0"
    device_address = "".join(page[0][1][:4]).replace(" ", "")
    assert device_address.startswith("tb1p" if taproot else "tb1q")
    assert program(device_address) == program(address)
    picture = frames / "code.png"
    if PICTURES:
        shutil.copy(picture, PICTURES / "device-receiving-qr.png")
    assert codes(picture) == [device_address]
    decoded = sparrow.ask(f"picture {picture}")
    assert decoded == device_address, (decoded, device_address)
    print("received   the same address on the device and in Sparrow, with the QR read from its pixels")

    if not shared:
        prove_address(folder, sparrow, address)

    for amount in "1.5", "0.7", "0.4":
        node("sendtoaddress", address, amount, wallet="miner")
    node("generatetodescriptor", 1, "raw(51)")

    def pay(name, amount):
        """Makes a payment up to the page with the buttons for the signer. Gives who is paid."""
        # What Bitcoin Core finds in the blocks for this account.
        balance = node("scantxoutset", "start", [export.read_text().strip()])["total_amount"]
        shop = node("getnewaddress", "", "bech32", wallet="miner")
        # Sparrow does not look again at an amount for which it had not seen the coins yet.
        sparrow.click("Transactions")
        sparrow.see("#balance", seconds=60, good=lambda text: text == f"{balance} BTC")
        sparrow.see("#mempoolBalance", seconds=60, good=lambda text: text == "0 BTC")
        sparrow.click("Send")
        form = {"#address|Pay to:": shop, "#label|Label:": name, "#amount|Amount:": str(amount)}
        # A block that comes in between empties the form.
        for _ in range(5):
            missing = [field for field in form if sparrow.see(field)[2] != form[field]]
            if not missing:
                break
            for field in missing:
                sparrow.enter(field, form[field])
        sparrow.click("Create Transaction")
        sparrow.click("Finalize Transaction for Signing")
        sparrow.see("Save Transaction")
        return shop

    def broadcast(name, signed, amount, shop):
        def load(path):
            sparrow.click("Load Transaction")
            sparrow.file("Open Transaction", path)

        load(signed)
        if shared:
            psbt = signed.read_bytes()
            encoded = base64.b64encode(psbt).decode()
            count = len(node("decodepsbt", encoded)["inputs"])
            for fields in maps(psbt)[1:1 + count]:
                assert sum(field[0] == 2 for field in fields) == 1
            cosigned = node("walletprocesspsbt", encoded, True, "ALL", True, False,
                            wallet="cosigner")["psbt"]
            combined = folder / f"{name}-cosigned.psbt"
            combined.write_bytes(base64.b64decode(cosigned))
            load(combined)
        sparrow.click("Broadcast Transaction")
        end = time.time() + 30
        while not (pool := node("getrawmempool")):
            if time.time() > end:
                sparrow.fail("nothing was broadcast")
            time.sleep(0.2)
        sparrow.shot(f"{name}-broadcast")
        [transaction] = pool
        node("generatetodescriptor", 1, "raw(51)")
        got = node("gettransaction", transaction, wallet="miner")
        assert got["confirmations"] == 1
        assert [(d["address"], d["amount"]) for d in got["details"]] == [(shop, amount)], got

    # ---- A payment with files ----
    shop = pay("lunch", 1.8)
    sparrow.click("Save Transaction")
    unsigned = folder / "lunch.psbt"
    sparrow.file("Save PSBT", unsigned)
    card_steps = [*open_shared, "down 2", "enter 2"] if shared else ["enter", "enter"]
    other_files = [listed] if shared else []
    signed, texts, first = signed_by_simulator(folder, "files", card_steps, unsigned, 1.8, shop, node, *other_files)
    # The same file as codes. Each program has its own order of the fields, and Bitcoin Core sorts them.
    ordered = lambda text: node("combinepsbt", [text])
    decoded = sparrow.ask("decode " + " ".join(texts))
    assert ordered(decoded) == ordered(base64.b64encode(signed.read_bytes()).decode())
    broadcast("lunch", signed, 1.8, shop)
    print("mined      a payment that went to the signer and back as files")

    # ---- A payment with QR codes ----
    # Sparrow goes back to the wallet with a click on its tab.
    sparrow.click(export.name)
    shop = pay("dinner", 0.3)
    if shared:
        sparrow.click("File")
        sparrow.click("Show PSBT as QR...")
        full = sparrow.codes(folder)
    else:
        # The button leaves the previous transactions out, and this cannot be changed.
        sparrow.click("Show QR")
        short = sparrow.codes(folder)
    if taproot and not shared:
        # DEFAULT binds all spent outputs. The short codes suffice.
        full = short
    elif not shared:
        (folder / "codes").write_text("\n".join(short))
        said = simulator(folder, "short", ["down", "enter", "scan codes"], folder / "codes")[2]
        assert "previous transaction" in " ".join(shown(said, "Refused")[0][1]), said
        print("refused    the codes behind the button Show QR, which lack the previous transactions")
        sparrow.click("File")
        sparrow.click("Show PSBT as QR...")
        full = sparrow.codes(folder)
    (folder / "codes").write_text("\n".join(full))
    qr_steps = [*open_shared, "down 3", "enter"] if shared else ["down", "enter"]
    signed, texts, second = signed_by_simulator(folder, "scanned", [*qr_steps, "scan codes"],
                                                folder / "codes", 0.3, shop, node, *other_files)
    # The way back would need a camera. Sparrow's own decoder gets the texts instead.
    back = folder / "dinner-signed.psbt"
    back.write_bytes(base64.b64decode(sparrow.ask("decode " + " ".join(texts))))
    broadcast("dinner", back, 0.3, shop)
    print(f"mined      a payment that went to the signer as {len(full)} and back as {len(texts)} codes")

    # ---- Both ways against fee sniping ----
    height, delay = (True, False), (False, True)
    seen = [first, second]
    if not taproot:
        if not shared:
            assert seen == [height] * 2, seen
        return
    # Forty fair coins fall on the same side once in 5 * 10^11 runs.
    while not {height, delay} <= set(seen) and len(seen) < 40:
        name = f"payment-{len(seen) + 1}"
        sparrow.click(export.name)
        shop = pay(name, 0.001)
        sparrow.click("Save Transaction")
        unsigned = folder / f"{name}.psbt"
        sparrow.file("Save PSBT", unsigned)
        signed, _, locks = signed_by_simulator(folder, name, ["enter", "enter"], unsigned, 0.001, shop, node)
        broadcast(name, signed, 0.001, shop)
        seen.append(locks)
        # Each payment has a tab. Many of them would push the wallet's tab out of the window.
        sparrow.key("ctrl+w")
    assert set(seen) == {height, delay}, seen
    print(f"mined      payments with a lock height and with a delay in blocks, both within {len(seen)} payments")


if __name__ == "__main__":
    sys.stdout.reconfigure(line_buffering=True)
    SIMULATOR = sys.argv[1]
    base = pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else None
    ordinary_unlock = UNLOCK
    modes = ("shared",) if sys.argv[3:] == ["shared"] else ("segwit", "taproot")
    for kind in modes:
        taproot, shared = kind == "taproot", kind == "shared"
        length = 24 if taproot else 12
        UNLOCK = ordinary_unlock if shared else dice_unlock(length)
        print(f"Sparrow {kind}, from the test words" if shared else f"Sparrow {kind}, from {length} dice words")
        if base:
            PICTURES = base / kind
            PICTURES.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="sparrow.") as folder:
            folder = pathlib.Path(folder)
            display = Display(1280, 960)
            try:
                display.manage(folder)
                main(folder, display, taproot, shared)
            finally:
                display.close()
