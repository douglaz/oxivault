"""split.py GENERATED DIR: cuts the translation into one Lean file for each topic.

One file would do, but then every proof is checked again after any change to the Rust. The
declarations and their order stay as Aeneas wrote them. A file imports only the topics that it needs,
and Lean refuses the result if that is wrong.
"""

import re
import sys
from pathlib import Path

# Topic, the Rust files in it, the topics that it needs.
TOPICS = [
    ("Common", ["refusal"], []),
    ("Hash", ["hash", "hmac", "ripemd160", "sha256", "sha512"], ["Common"]),
    ("WordList", ["word_list"], []),
    ("Words", ["words"], ["Common", "Hash", "WordList"]),
    ("Dice", ["dice"], ["Hash", "WordList"]),
    ("WordCode", ["word_code"], ["Common", "Hash", "WordList", "Words", "Dice"]),
    ("Derive", ["curve", "derive"], ["Common", "Hash", "Words"]),
    ("Taproot", ["taproot"], ["Hash", "Derive"]),
    ("Address", ["address"], ["Common", "Hash"]),
    ("File", ["digest", "fields_v2", "keys", "psbt", "transactions", "unsigned", "wire"],
     ["Common", "Hash", "Derive"]),
    ("Message", ["message"], ["File", "Taproot"]),
    ("Descriptor", ["descriptor"], ["Common", "Hash", "Derive", "File"]),
    ("Claims", ["claims"], ["Common", "Hash", "Derive", "Address", "File", "Taproot"]),
    ("Review", ["change", "money", "review", "signed", "signing"],
     ["Common", "Hash", "Derive", "Address", "File", "Claims", "Taproot"]),
    ("Texts", ["texts"], ["Common", "Hash", "Derive", "Address"]),
    ("Pages", ["pages", "session"], ["Common", "Hash", "Derive", "Address", "File", "Claims",
                                     "Review", "Texts"]),
    ("MessageReview", ["message_review"], ["Message", "Pages"]),
    ("SharedWallet", ["approval", "shared_wallet", "shared_script"],
     ["Common", "Hash", "Derive", "Descriptor", "Address", "Pages"]),
    ("SharedReview", ["shared_review"],
     ["Common", "Hash", "Derive", "Descriptor", "Address", "File", "Review", "SharedWallet",
      "Texts", "Pages"]),
    ("Codes", ["bbqr", "joining", "splitting"], ["Common", "Hash", "Address"]),
    ("Updater", ["image", "problem", "unwrapping", "updater"], ["Common", "Hash"]),
]

text = Path(sys.argv[1]).read_text()
head, body = text.split("\nnamespace core_rs\n\n")
body, end = body.rsplit("\nend core_rs", 1)
assert not end.strip()

topic_of = {file: topic for topic, files, _ in TOPICS for file in files}
found = {topic: [] for topic, _, _ in TOPICS}
for declaration in re.split(r"\n(?=/-- )", body):
    source, = re.findall(r"^    Source: '(?:src/(\w+)\.rs|/rustc/[^']*)'", declaration, re.M)
    found[topic_of[source] if source else "Common"].append(declaration)

out = Path(sys.argv[2])
for topic, _, needs in TOPICS:
    imports = "".join(f"public import OxivaultSigner.Generated.{need}\n" for need in needs)
    start = head.replace("public import Aeneas\n", "public import Aeneas\n" + imports)
    assert start != head or not needs
    (out / f"{topic}.lean").write_text(
        f"{start}\nnamespace core_rs\n\n" + "\n".join(found[topic]).rstrip() + "\n\nend core_rs\n")
