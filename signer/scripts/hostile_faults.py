"""Puts deliberate faults into a copy of the signer and checks that the targets of `../hostile` notice them.

hostile_faults.py SIGNER [NAME...]

Each fault is one that a rule of a target is there for. The target gets the inputs that are stored for it, and
not those of long runs, which others do not have. It must break one of its rules. Without a fault, it must not.
"""

import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

# target, name, file, old text (which must occur exactly once), new text, and more such pairs
FAULTS = [
    ("program", "message-space-hidden", "screen/src/message.rs",
     "row.push(crate::oled::VISIBLE_SPACE)", "row.push(b' ')"),
    ("program", "message-outpoint-ignored", "screen/src/message.rs",
     "|| tx[5..37] != id", "|| (false && tx[5..37] != id)"),
    ("program", "message-payment-title", "screen/src/message.rs",
     'b"Message text"', 'b"Output 1: payment"'),
    ("program", "message-default-schnorr", "screen/src/message.rs",
     "put(&[1, 0, 0])?", "put(&[0, 0, 0])?"),
    ("card", "writes-over-used-clusters", "files/src/write.rs",
     "Some(last) => from = last + 1,", "Some(_) => return Ok(first),"),
    ("card", "table-in-the-boot-block", "files/src/read.rs", "|| half(block, 14) == 0", ""),
    ("card", "folder-goes-on-in-a-file", "files/src/write.rs", "if uses > 1 || cluster == self.root {", "if false {"),
    ("card", "file-of-another-card", "card/src/lib.rs",
     "found = same.then(|| entry.file());", "found = Some(entry.file());\n            let _ = same;"),
    ("card", "accepts-half-a-file", "card/src/lib.rs", "return Err(FileError::Broken);", "break;"),
    # Each of these two would notice what the other one misses.
    ("card", "does-not-read-back", "files/src/write.rs", "if now == *bytes {", "if true {",
     "result.is_ok() && !self.reads(card, name, bytes)", "false"),
    ("codes", "takes-another-part", "core/src/joining.rs",
     "if !is_there(&self.bytes, place, header.encoding, data, size) {", "if false {"),
    ("codes", "last-part-too-long", "core/src/joining.rs", "(self.size == 0 || size <= self.size)", "true"),
    ("codes", "bits-behind-the-end", "core/src/bbqr.rs", " && last % (1 << (bits % 8)) == 0", ""),
    ("codes", "leaves-out-a-byte", "core/src/splitting.rs",
     "&self.file[start..]", "&self.file[start..self.file.len() - (self.total > 5) as usize]"),
    ("curve", "schnorr-with-odd-y", "curve/src/schnorr.c", "(affine[63] & 1) == 0 && ", ""),
    ("curve", "schnorr-without-zero", "curve/src/schnorr.c", " && !is_qelem_zero_vartime(s)", ""),
    ("curve", "ecdsa-with-any-first-byte", "curve/src/hacl.rs", "let mut raw = [0; 64];",
     "let mut raw = [0; 64];\n    let mut public_key = *public_key;\n    public_key[0] &= 3;"),
    ("payment", "change-far-away", "core/src/change.rs", "const GAP: u64 = 100;", "const GAP: u64 = 101;"),
    ("payment", "change-at-100000", "core/src/change.rs", "path.index < 100_000", "path.index <= 100_000"),
    ("payment", "amount-of-other-coin", "core/src/review.rs",
     "output.amount != spent.amount || output.script", "output.script"),
    ("payment", "takes-a-coin-of-zero", "core/src/review.rs", "if output.amount == 0 {", "if false {"),
    ("payment", "fee-not-warned", "core/src/pages.rs", "facts.fee * 20 > payments", "facts.fee * 19 > payments"),
    ("payment", "fee-beside-our-own-payment", "core/src/pages.rs",
     "                facts.payments\n", "                facts.payments + facts.to_ourselves\n"),
    ("payment", "no-page-for-the-lock", "core/src/pages.rs", "4 if facts.lock_height != 0", "4 if false"),
    ("payment", "no-page-for-the-delay", "core/src/pages.rs", "5 if facts.delay != 0", "5 if false"),
    ("payment", "shows-the-last-delay", "core/src/review.rs", "if blocks > longest {", "if blocks > 0 {"),
    ("payment", "takes-a-delay", "core/src/review.rs", "if sequence & 0x0040_0000 != 0 {", "if false {"),
    ("payment", "takes-a-lock-by-time", "core/src/review.rs", "if lock >= 500_000_000 {", "if false {"),
    ("payment", "skips-duplicate-inputs", "core/src/review.rs",
     "        refuse_duplicates(file.transaction())?;\n", ""),
    ("payment", "digest-without-lock-time", "core/src/digest.rs",
     "hasher.update(&transaction.lock_time().to_le_bytes());", "hasher.update(&[0; 4]);"),
    ("picture", "takes-a-spoiled-code", "sight/src/code.rs", "    sums(bytes) == [0; MOST]\n", "    true\n",
     "    if 2 * wrong + spare > correcting {\n        return false;\n    }\n", ""),
    ("picture", "dots-beside-the-picture", "sight/src/lib.rs",
     "inside.contains(&x) && inside.contains(&y) && ", "x >= 0 && "),
    ("picture", "every-group-of-finders", "sight/src/lib.rs", "const TRIES: usize = 8;", "const TRIES: usize = 2000;"),
    ("picture", "text-without-an-end", "sight/src/code.rs", "*text.get_mut(length)? = byte;", "text[length] = byte;"),
    ("picture", "goes-on-after-the-end", "sight/src/lib.rs", "over.set(over.get() || !go_on());",
     "over.set(!go_on());"),
    ("program", "dice-no-word-comparison", "screen/src/dice.rs",
     "wrong_word(written.0.as_bytes(), typed.0.as_bytes())", "wrong_word(&[], &[])"),
    ("program", "dice-compares-first-word", "screen/src/dice.rs",
     "wrong_word(written.0.as_bytes(), typed.0.as_bytes())",
     "wrong_word(written.0.as_bytes().split(|b| *b == b' ').next().unwrap_or(b\"\"),"
     " typed.0.as_bytes().split(|b| *b == b' ').next().unwrap_or(b\"\"))"),
    ("program", "dice-skips-a-word-page", "screen/src/dice.rs",
     "Key::Next => first += ROWS,", "Key::Next => first += if first == 0 { 2 * ROWS } else { ROWS },"),
    ("program", "signs-with-enter", "screen/src/keys.rs",
     "Press::Right | Press::Down | Press::Enter => Key::Next,",
     "Press::Enter if last => Key::Approve,\n                Press::Right | Press::Down | Press::Enter => Key::Next,"),
    ("program", "leaves-out-pages", "core/src/session.rs",
     "position: self.position + 1,", "position: self.count - 1,"),
    ("program", "never-locks", "screen/src/quiet.rs", "if self.ticks >= LONGEST {", "if self.ticks > LONGEST {"),
    ("program", "saves-the-wrong-memory", "screen/src/app.rs",
     "self.joiner.lend()[..bytes.len()].copy_from_slice(bytes);", ""),
    ("program", "shared-key-for-another-script", "core/src/derive.rs",
     "bytes[9..13].copy_from_slice(&(HARDENED + 2).to_be_bytes());",
     "bytes[9..13].copy_from_slice(&(HARDENED + 1).to_be_bytes());"),
    ("program", "a-finger-that-slides", "touch/src/finger.rs",
     "State::Down { start, now } if start == now => start,", "State::Down { now, .. } => now,"),
    ("program", "payment-file-stays", "screen/src/app.rs", "        self.file.zeroize();\n", ""),
    ("program", "signed-file-stays", "screen/src/app.rs", "        self.joiner.lend().zeroize();\n", ""),
    ("program", "public-keys-stay", "screen/src/app.rs", "        self.keys.fill(WalletKey::EMPTY);\n", ""),
    ("program", "signatures-stay", "screen/src/app.rs", "        self.signatures.fill(Signature::EMPTY);\n", ""),
    ("program", "last-code-stays", "screen/src/app.rs", "        self.painter.wipe();\n", ""),
    ("program", "scanned-text-stays", "screen/src/app.rs",
     "        // Somebody may have shown a code of seed words.\n        self.face.device().forget_scan();\n", ""),
    ("program", "words-code-stays", "screen/src/backup.rs", "        self.face.device().forget_scan();\n", ""),
    # The Mk4 and the Maix Cube.
    ("program", "mk4-long-page-number", "screen/src/mk4/mod.rs",
     "if number > 1 && line.as_bytes().len() + 3 + right.len() <= oled::LEGEND_COLUMNS {",
     "let _ = right;\n    if number > 1 {"),
    ("program", "mk4-signs-with-ok", "screen/src/mk4/mod.rs",
     "Press::Letter(b'3') if last => Key::Approve,", "Press::Enter | Press::Letter(b'3') if last => Key::Approve,"),
    ("program", "mk4-picture-stays", "screen/src/mk4/mod.rs",
     "*self.0.frame = Frame::new();\n        self.0.device.show(self.0.frame);", "*self.0.frame = Frame::new();"),
    ("program", "cube-long-page-number", "buttons/src/lib.rs",
     'Line::<30>::of(&[b"Page ", at', 'Line::<13>::of(&[b"Page ", at'),
    ("program", "cube-signs-with-enter-alone", "buttons/src/lib.rs",
     "self.pick(&page, 1, false)?", "self.pick(&page, 0, false)?"),
    ("program", "cube-asks-only-once", "buttons/src/lib.rs",
     '0 if self.sure(question, text, b"Not yet", now)? => Key::Approve,',
     '0 if self.sure(question, text, b"Not yet", now)? || true => Key::Approve,'),
    ("program", "cube-picture-stays", "buttons/src/lib.rs",
     "*self.frame = Frame::new();\n        self.device.show(self.frame);", "*self.frame = Frame::new();"),
    # Shared wallets.
    ("program", "list-without-its-last-page", "core/src/shared_wallet.rs",
     "signers + 2 + (required as usize == signers) as usize", "signers + 1 + (required as usize == signers) as usize"),
    ("program", "leaves-out-a-payment-page", "core/src/shared_review.rs",
     "SharedPaymentAnswer::Reading(Self {\n                position: self.position + 1,",
     "SharedPaymentAnswer::Reading(Self {\n"
     "                position: self.position + 1 + (self.position == 0 && self.count > 2) as usize,"),
    ("program", "takes-a-changed-approval", "core/src/approval.rs", "    difference == 0\n", "    difference == 0 || true\n"),
    ("program", "opens-without-yes", "core/src/shared_wallet.rs",
     "Key::Approve => RegisteredAnswer::Approved(self.wallet),",
     "Key::Approve | Key::Next => RegisteredAnswer::Approved(self.wallet),"),
    ("program", "list-stays-after-closing", "screen/src/shared.rs", "            storage.zeroize();\n", ""),
    ("program", "change-of-another-list", "core/src/shared_review.rs",
     "if expected.as_slice() != program", "if kind == INPUT_KEY && expected.as_slice() != program"),
    ("shared", "signs-for-another-list", "core/src/shared_review.rs",
     "if expected.as_slice() != program", "if kind != INPUT_KEY && expected.as_slice() != program"),
    ("shared", "script-without-its-length", "core/src/digest.rs",
     "(&[script.len() as u8], script, &[])", "(&[], script, &[])"),
    ("shared", "approval-without-its-name", "core/src/approval.rs", "    mac.update(name);\n", ""),
    ("updater", "asks-for-no-attempt", "updater/src/flow.rs",
     "self.ask(&pages::few(self.updater.left()))?;", ""),
    ("updater", "few-attempts-by-computer", "updater/src/usb.rs", "b'I' => self.install(machine),",
     "b'I' => self.install(machine),\n            b'F' => self.updater.use_one().map_err(End::from),"),
    ("updater", "signature-not-checked", "core/src/updater.rs",
     "if !self.back.signed_by(verifier, image.key) {", "if false {"),
    ("updater", "no-warning-of-no-way-back", "updater/src/flow.rs", "if image.forbids_older {", "if false {"),
    ("updater", "wrong-count-of-files", "updater/src/card.rs", "count += 1;", "count += 2;"),
]

SIGNER = Path(sys.argv[1]).resolve()
WORK = SIGNER / ".work" / "hostile"
COPY = WORK / "faults" / "signer"
SKIPPED = shutil.ignore_patterns("target", ".work", ".deps", ".lake", "artifacts", "corpus")


def replay(target):
    """Gives all inputs to a target. Says what broke, or nothing."""
    build = subprocess.run(["cargo", "build", "--quiet", "--release", "--locked", "--example", "replay"],
                           cwd=COPY / "hostile", text=True, capture_output=True)
    if build.returncode:
        sys.exit(f"does not compile\n{build.stderr}")
    program = Path(os.environ["CARGO_TARGET_DIR"]) / "release" / "examples" / "replay"
    # A run that takes this long hangs: it says nothing about the rules, and ends the whole script. The full gate
    # runs much beside it, and all inputs of `program` have then needed more than 10 minutes.
    run = subprocess.run([program, target, SIGNER / "hostile" / "corpus" / target],
                         text=True, capture_output=True, errors="replace", timeout=2400)
    if run.returncode == 0:
        return None
    where = re.search(r"panicked at (\S+?):\d+:\n(.*)", run.stderr)
    what = f"{where[1]}: {where[2][:70]}" if where else f"ended with {run.returncode}"
    # The replay names each input before it gives it to the target.
    return f"{what} ({Path(run.stdout.split(chr(10))[-2]).name})"


def main():
    began = time.time()
    wanted = sys.argv[2:]
    chosen = [fault for fault in FAULTS if not wanted or fault[1] in wanted]
    os.environ["CARGO_TARGET_DIR"] = str(WORK / "faults" / "target")
    if COPY.exists():
        shutil.rmtree(COPY)
    shutil.copytree(SIGNER, COPY, ignore=SKIPPED, symlinks=True,
                    copy_function=shutil.copy)  # new times, or cargo keeps what it built from the last fault
    bad = 0
    for target in sorted({fault[0] for fault in chosen}):
        broken = replay(target)
        bad += broken is not None
        print(f"{target:8} {'without a fault':28} {broken or 'keeps every rule'}", flush=True)
    for target, name, file, *pairs in chosen:
        source = COPY / file
        text = changed = source.read_text()
        for old, new in zip(pairs[::2], pairs[1::2]):
            if changed.count(old) != 1:
                sys.exit(f"{name}: the text to change occurs {changed.count(old)} times")
            changed = changed.replace(old, new)
        source.write_text(changed)
        broken = replay(target)
        source.write_text(text)
        bad += broken is None
        print(f"{target:8} {name:28} {broken or 'NOT NOTICED'}", flush=True)
    print(f"{len(chosen)} faults, {bad} not as they should be, in {time.time() - began:.0f} s")
    shutil.rmtree(COPY)
    sys.exit(bool(bad) or not chosen)


main()
