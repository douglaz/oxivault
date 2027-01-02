"""Puts deliberate faults into copies of the Rust and checks that each one is caught.

For each fault: copy the project, change the Rust, make sure that it still compiles, translate it
again and build the proofs. The fault is caught if a proof or theorem fails. Some faults are
about Rust's privacy rules, which the proofs take for granted; the privacy checks must catch them. An
unchanged copy must pass everything.

The examples and the Rust tests do not count as catching a fault. Whether the Rust tests notice is
shown for comparison.

`faults.caught` says which proof caught each fault the last time. That one is built first, which saves
building the others beside it. If it still holds, all are built, so a wrong line there costs time and
nothing else. The option --record writes the file again.
"""

import os
import re
import shutil
import signal
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

# rule, name, file, old text (which must occur exactly once), new text
FAULTS = [
    ("BIP-322", "message-field", "message_review", "self.head[5..], 9", "self.head[5..], 8"),
    ("BIP-322", "message-empty", "message_review", "text.is_empty()", "false"),
    ("BIP-322", "message-too-long", "message_review", "MAX_MESSAGE: usize = 240", "MAX_MESSAGE: usize = 241"),
    ("BIP-322", "message-control", "message_review", "0x20..=0x7e", "0x1f..=0x7e"),
    ("BIP-322", "message-page", "message_review", "(self.position - 2)", "(self.position - 1)"),
    ("BIP-322", "message-address", "message_review", "address(&key.tap_script)", "address(&[0; 34])"),
    ("BIP-322", "message-early", "message_review", "Key::Approve if self.position + 1 ==",
     "Key::Approve if self.position + 1 <="),
    ("BIP-322", "message-cancel", "message_review", "Key::Cancel => MessageAnswer::Cancelled",
     "Key::Cancel => MessageAnswer::Approved(self.request)"),
    ("BIP-322", "message-public", "message_review", "    position: usize,", "    pub position: usize,"),
    ("BIP-322", "message-unchecked", "message_review", "if !curve.verify", "if false && !curve.verify"),
    ("BIP-322", "message-other-text", "message_review", "message_digest(self.text", "message_digest(&[]"),
    ("BIP-322", "message-tag", "message", 'b"BIP0322-signed-message"', 'b"BIP0322-signed-messagE"'),
    ("BIP-322", "message-null-index", "message", "0xff, 34, 0, 32", "0xfe, 34, 0, 32"),
    ("BIP-322", "message-output", "message", "1, 0x6a", "1, 0x51"),
    ("BIP-322", "message-segwit-type", "message", "&[1, 0, 0, 0]", "&[2, 0, 0, 0]"),
    ("BIP-322", "message-tap-type", "message", "&[0, 1]", "&[0, 0]"),
    ("BIP-322", "proof-as-payment", "review", "if output.amount == 0 {", "if false {"),
    ("S1", "shared-checksum-bit", "descriptor", "Some(checksum_text(sum ^ 1))",
     "Some(checksum_text(sum ^ 2))"),
    ("S2", "shared-own-chain", "shared_wallet", " || key.chain_code() != stated.chain", ""),
    ("S3", "shared-sort-reversed", "shared_script", "return left[i] < right[i];",
     "return left[i] > right[i];"),
    ("S4", "shared-funding-inverted", "shared_review", "if find(map, 0x00)?.is_none()",
     "if find(map, 0x00)?.is_some()"),
    ("S6", "shared-skip-page", "shared_review", "position: 0,", "position: 1,"),
    ("R1", "receiving-change-branch", "claims", "            change: false,", "            change: true,"),
    ("R1", "receiving-other-kind", "claims", "            taproot,\n            account,",
     "            taproot: !taproot,\n            account,"),
    ("R1", "receiving-previous-index", "claims", "            index,",
     "            index: if index == 0 { 0 } else { index - 1 },"),
    ("R1", "receiving-first-account", "claims", "            account,", "            account: 0,"),
    # BIP-340 tagged hashes and BIP-341 key-only outputs.
    ("G1", "single-tag-prefix", "taproot", "    state.update(&prefix);\n    state.update(message);",
     "    state.update(message);"),
    ("G1", "wrong-tweak-tag", "taproot", 'b"TapTweak"', 'b"TapTweAk"'),
    ("G1", "hashes-parity", "taproot", "&public[1..]", "&public[..]"),
    ("G1", "ignores-odd-key", "taproot", "public[0] == 2", "public[0] != 0"),
    ("G1", "negates-even-key", "taproot", "public[0] == 2", "public[0] == 3"),
    ("G1", "untweaked-output", "taproot", "curve.public_key(&tweaked)", "curve.public_key(secret)"),
    ("G1", "wrong-witness-version", "taproot", "script[0] = 0x51", "script[0] = 0x00"),
    ("G1", "includes-output-parity", "taproot", "&output[1..]", "&output[..32]"),
    # Hashes
    ("hashes", "wrong-sha-constant", "sha256", "0x428a_2f98", "0x428a_2f99"),
    ("hashes", "wrong-sha-rotation", "sha256", "x.rotate_right(6) ^", "x.rotate_right(5) ^"),
    ("hashes", "skips-last-round", "sha256", "for t in 0..64 {\n            working",
     "for t in 0..63 {\n            working"),
    ("hashes", "counts-block-end-wrong", "hash", "if self.filled == B {",
     "if self.filled == B - 1 {"),
    ("hashes", "counts-bytes-not-bits", "hash", "self.length.wrapping_mul(8)",
     "self.length.wrapping_mul(1)"),
    ("hashes", "swaps-ripemd-lines", "ripemd160", "x[R_PARALLEL[j]]", "x[R[j]]"),
    ("hashes", "hashes-once", "hash", "hasher.finish_twice()", "hasher.finish()"),
    # Hashes for keys
    ("H2", "wrong-sha512-constant", "sha512", "0x7137_4491_23ef_65cd", "0x7137_4491_23ef_65cc"),
    ("H2", "wrong-sha512-rotation", "sha512", "x.rotate_right(61) ^", "x.rotate_right(60) ^"),
    ("H2", "length-in-64-bits", "hash", "self.pad(&self.bits().to_be_bytes());",
     "self.pad(&((self.bits() as u64) as u128).to_be_bytes());"),
    ("H2", "hashes-key-of-one-block", "hmac", "if key.len() > BLOCK {", "if key.len() >= BLOCK {"),
    ("H2", "inner-mask-outside", "hmac", "outer.update(&mask(&block, 0x5c));",
     "outer.update(&mask(&block, 0x36));"),
    ("H2", "one-iteration-less", "hmac", "for _ in 1..iterations {", "for _ in 2..iterations {"),
    ("H2", "keeps-last-round-only", "hmac", "sum = xor(&sum, &last);", "sum = last;"),
    # Dice words
    ("D1 dice", "dice-throw-left-out", "dice", "let mut digest = sha256(rolls);",
     "let mut digest = sha256(&rolls[1..]);"),
    ("D1 dice", "dice-throws-reversed", "dice", "let mut digest = sha256(rolls);",
     "let mut turned = [0; MAX_THROWS];\n"
     "    for i in 0..rolls.len() { turned[i] = rolls[rolls.len() - 1 - i]; }\n"
     "    let mut digest = sha256(&turned[..rolls.len()]);"),
    ("D1 dice", "dice-digits-as-numbers", "dice", "let mut digest = sha256(rolls);",
     "let mut digits = [0; MAX_THROWS];\n"
     "    for i in 0..rolls.len() { digits[i] = rolls[i] - b'0'; }\n"
     "    let mut digest = sha256(&digits[..rolls.len()]);"),
    ("D1 dice", "dice-last-half", "dice", "&digest[..16]", "&digest[16..]"),
    ("D1 dice", "dice-49-accepted", "dice", "Self::Twelve => 50,", "Self::Twelve => 49,"),
    ("D1 dice", "dice-98-accepted", "dice", "Self::TwentyFour => 99,", "Self::TwentyFour => 98,"),
    ("D1 dice", "dice-wrong-checksum", "dice", "entropy, checksum[0], 11 * i",
     "entropy, checksum[0] ^ 0x80, 11 * i"),
    # Seed words
    ("K1", "accepts-bad-checksum", "words", "as u32 != reading.waiting {",
     "as u32 != reading.waiting && reading.words != 15 {"),
    ("K1", "accepts-nine-words", "words", "if reading.words < 12 ", "if reading.words < 9 "),
    ("K1", "ignores-first-letters", "words", "if byte == 0 || self.word >> 56 != 0 {",
     "if byte == 0 {"),
    ("K1", "two-words-swapped", "word_list", "0x6162696c697479, 0x61626c65,",
     "0x61626c65, 0x6162696c697479,"),
    ("K1", "accepts-any-passphrase", "words", "if byte < 0x20 || byte > 0x7e {",
     "if byte < 0x20 || byte > 0xfe {"),
    ("K1", "fewer-rounds-for-seed", "words", "passphrase, 2048)", "passphrase, 2047)"),
    # Seed words in a QR code, and the check of a backup
    ("Q1", "code-words-exchanged", "word_code", "match four_digits(code, 4 * i) {",
     "match four_digits(code, if i < 2 { 4 - 4 * i } else { 4 * i }) {"),
    ("Q1", "code-with-any-checksum", "word_code", "            check_end(&reading)?;\n", ""),
    ("Q2", "draws-last-digit-twice", "word_code", "(number / 10 % 10)", "(number % 10)"),
    ("K3", "compares-fingerprints", "derive",
     "self.key.secret == other.key.secret && self.key.chain_code == other.key.chain_code",
     "self.fingerprint == other.fingerprint"),
    ("K2", "wrong-purpose", "derive", "if taproot { 86 }", "if taproot { 84 }"),
    ("K2", "path-loses-purpose", "derive", "curve, path.taproot, path.account", "curve, false, path.account"),
    ("L1", "change-across-purposes", "change", " && path.taproot == taproot", ""),
    ("L1", "first-account-kind", "change", "Accounts::One(path.account, path.taproot)",
     "Accounts::One(path.account, false)"),
    ("X1", "path-shows-wrong-purpose", "texts", 'b"m/86h/1h/"', 'b"m/84h/1h/"'),
    # The wallet's keys
    ("K2", "hardened-step-done-as-normal", "derive", "let parent = if number >= HARDENED {",
     "let parent = if number > HARDENED {"),
    ("K2", "main-network-keys", "derive", ".child(curve, HARDENED + 1)\n    }",
     ".child(curve, HARDENED)\n    }"),
    ("K2", "account-not-hardened", "derive", "self.coin(curve, taproot)?.child(curve, HARDENED + account)",
     "self.coin(curve, taproot)?.child(curve, account)"),
    ("K2", "child-without-its-parent", "derive", "Some(secret) => Ok(PrivateKey { secret, chain_code }),",
     "Some(_) => Ok(PrivateKey { secret: tweak, chain_code }),"),
    ("K2", "keeps-chain-code", "derive", "Some(secret) => Ok(PrivateKey { secret, chain_code }),",
     "Some(secret) => Ok(PrivateKey { secret, chain_code: self.chain_code }),"),
    ("K2", "change-from-receiving-branch", "derive", ".child(curve, path.change as u32)?",
     ".child(curve, 0)?"),
    ("K2", "fingerprint-of-first-account", "derive", "let fingerprint = key.fingerprint(curve)?;",
     "let fingerprint = key.child(curve, HARDENED + 84)?.fingerprint(curve)?;"),
    ("K2", "accepts-invalid-master", "derive", "        public_key(curve, &secret)?;\n", ""),
    ("K2", "index-may-be-hardened", "derive", "if path.index >= HARDENED {", "if path.index > HARDENED {"),
    # The keys that a file is about
    ("own keys", "trusts-keys-that-were-there", "claims", "keys: &space[..count],", "keys: space,"),
    ("own keys", "no-keys-for-outputs", "claims",
     "0..file.transaction().input_count() + file.transaction().output_count() {",
     "0..file.transaction().input_count() {"),
    ("own keys", "change-key-of-receiving-branch", "claims", "master.key(curve, path)?",
     "master.key(curve, KeyPath { change: false, ..path })?"),
    ("own keys", "keeps-only-the-last-key", "claims", "space[count] = derive_one",
     "space[count / 2] = derive_one"),
    ("own keys", "writes-behind-the-memory", "claims", "if count >= space.len() {",
     "if count > space.len() {"),
    ("own keys", "takes-the-key-in-the-file", "keys",
     "if key.path == path && same_origin(key, public_key) {", "if key.path == path {"),
    # Signing
    ("signing", "ignores-the-check", "signing",
     "if !curve.verify(&key.public_key, &digest, &signature) {",
     "if !curve.verify(&key.public_key, &digest, &signature) && i > 64 {"),
    ("signing", "checks-the-first-signature-only", "signing",
     "if !curve.verify(&key.public_key, &digest, &signature) {",
     "if i == 0 && !curve.verify(&key.public_key, &digest, &signature) {"),
    ("signing", "signs-with-another-key", "signing", "wallet.master.key(curve, key.path)?",
     "wallet.master.key(curve, crate::KeyPath { index: 0, ..key.path })?"),
    ("signing", "checks-with-another-key", "signing", "curve.verify(&key.public_key,",
     "curve.verify(&wallet.keys[0].public_key,"),
    ("signing", "checks-another-digest", "signing", "curve.verify(&key.public_key, &digest,",
     "curve.verify(&key.public_key, &[0; 32],"),
    ("signing", "writes-before-the-check", "review",
     "        sign_all(curve, self.file, self.wallet, &self.hashes, space)?;\n"
     "        signed::write(self.file, self.wallet, &space[..self.input_count()], out)",
     "        let length = signed::write(self.file, self.wallet, &space[..self.input_count()], out)?;\n"
     "        sign_all(curve, self.file, self.wallet, &self.hashes, space)?;\n        Ok(length)"),
    ("signing", "marks-the-memory-first", "review",
     "        sign_all(curve, self.file, self.wallet, &self.hashes, space)?;",
     "        if !out.is_empty() {\n            out[0] = 0x70;\n        }\n"
     "        sign_all(curve, self.file, self.wallet, &self.hashes, space)?;"),
    ("signing", "leaves-out-the-last-signature", "signing",
     "for i in 0..file.transaction().input_count() {",
     "for i in 1..file.transaction().input_count() {"),
    ("signing", "der-without-a-sign-byte", "signing", "number[i + 1] < 0x80", "number[i + 1] <= 0x80"),
    ("signing", "der-with-a-needless-zero", "signing", "while i < 32 &&", "while i < 31 &&"),
    ("signing", "der-swaps-r-and-s", "signing", "let (r, s) = halves(signature);",
     "let (s, r) = halves(signature);"),
    # Transactions
    ("parser", "accepts-longer-count", "wire", "0xfe => (self.u32()? as u64, 0x1_0000)",
     "0xfe => (self.u32()? as u64, 0xffff)"),
    ("parser", "swaps-count-bytes", "wire", "u16::from_le_bytes([b[0], b[1]])",
     "u16::from_le_bytes([b[1], b[0]])"),
    ("parser", "refuses-last-byte", "wire", "if count > self.rest.len() as u64 {",
     "if count >= self.rest.len() as u64 {"),
    ("parser", "accepts-trailing-bytes", "unsigned",
     "let lock_time = reader.u32()?;\n        reader.finish()?;", "let lock_time = reader.u32()?;"),
    ("parser", "accepts-short-input-scripts", "unsigned", "if !script.is_empty() {",
     "if script.len() > 1 {"),
    ("parser", "one-too-many", "unsigned", "if count > limit as u64 {",
     "if count > limit as u64 + 1 {"),
    ("parser", "one-too-few", "unsigned", "if count > limit as u64 {", "if count >= limit as u64 {"),
    ("parser", "forgets-sequence", "transactions",
     "let sequence = reader.u32()?;\n    let input = Input {\n        txid,\n        vout,\n        sequence,",
     "reader.u32()?;\n    let input = Input {\n        txid,\n        vout,\n        sequence: 0xffff_ffff,"),
    # From a firmware file to its image
    ("U1", "file-for-another-place", "unwrapping", "if self.number(285) != FLASH {",
     "if self.number(285) & 0xffff != FLASH & 0xffff {"),
    ("U1", "ignores-the-check-sum", "unwrapping", "if sum != self.sum {",
     "if sum != self.sum && self.size > 0x10_0000 {"),
    ("U1", "wrong-check-sum", "unwrapping", "0xedb8_8320", "0xedb8_8321"),
    ("U1", "more-than-one-part", "unwrapping", "&& self.number(281) == 1", "&& self.number(281) >= 1"),
    ("U1", "head-one-byte-longer", "unwrapping", "if at < HEAD {", "if at <= HEAD {"),
    ("U1", "file-may-end-early", "unwrapping", "if self.taken != self.size {",
     "if self.taken < self.size - 4 {"),
    ("U1", "ignores-the-end-mark", "unwrapping", r'is(&self.tail[6..12], b"\x1a\x01UFD\x10")',
     r'is(&self.tail[8..12], b"UFD\x10")'),
    # From the pieces to the memory
    ("U2", "words-the-wrong-way", "updater", "u32::from_le_bytes(self.word)",
     "u32::from_be_bytes(self.word)"),
    ("U2", "starts-inside-a-word", "updater", "START + (self.sent.length - self.sent.length % 4)",
     "START + self.sent.length"),
    ("U2", "part-of-a-word-at-the-end", "updater", "if place == 3 {",
     "if place == 3 || self.file.missing() == TAIL as u32 {"),
    ("U2", "area-not-at-a-word", "updater", "pub const START: u32 = 0x40_0000;",
     "pub const START: u32 = 0x40_0002;"),
    ("U2", "forgets-the-last-word", "updater", "if place == 3 {",
     "if place == 3 && self.file.missing() != TAIL as u32 {"),
    ("U2", "takes-more-than-the-file", "updater", "if piece.len() as u32 > self.file.missing() {",
     "if piece.len() as u32 > self.file.missing() + 1 {"),
    # From the memory to the installation
    ("U3", "address-for-a-distance", "updater", "            start: START,\n            length,",
     "            start: 0x9000_0000 + START,\n            length,"),
    ("U3", "ignores-the-signature", "updater", "if !self.back.signed_by(verifier, image.key) {",
     "if !self.back.signed_by(verifier, image.key) && image.key != 0 {"),
    ("U3", "confirmed-before-the-check", "updater", "if self.step != Step::Confirm {",
     "if self.step != Step::Confirm && self.step != Step::Memory {"),
    ("U3", "confirmed-before-the-pin", "updater", "if self.step != Step::Confirm {",
     "if self.step != Step::Confirm && self.step != Step::Pin {"),
    ("U3", "does-not-compare-the-memory", "updater", "if !self.back.same_as(&self.sent) {",
     "if self.back.length != self.sent.length {"),
    ("U3", "keeps-the-old-image", "updater", "        self.cancel();\n        let around",
     "        let around"),
    ("U3", "wrong-pin-goes-on", "updater", "        if right {", "        if right || left > 12 {"),
    ("U3", "installs-another-length", "updater", "let length = self.back.length;",
     "let length = LONGEST;"),
    ("U3", "developer-may-lock-out", "image", "if key == 0 && forbids_older {",
     "if key == 1 && forbids_older {"),
    ("U3", "for-any-device", "image", "if self.number(32) & model.hardware_bit() == 0 {",
     "if self.number(32) == 0 {"),
    ("U3", "mk4-as-q", "image", "Model::Mk4 => 0x08,", "Model::Mk4 => 0x10,"),
    ("U3", "q-as-mk4", "image", "Model::Q => 0x10,", "Model::Q => 0x08,"),
    ("U3", "shorter-than-its-header-says", "image", "if self.number(24) != self.length {",
     "if self.number(24) < self.length {"),
    ("U3", "checks-with-the-first-key", "image", "&KEYS[key as usize]", "&KEYS[0]"),
    ("U3", "signature-not-about-a-byte", "image", "if at < SIGNATURE_AT {",
     "if at < SIGNATURE_AT - 1 {"),
    # Attempts at the PIN
    ("U4", "warns-one-too-late", "updater", "if left < FEW {", "if left < FEW - 1 {"),
    ("U4", "warns-only-once", "updater", "if left < FEW {", "if left == FEW - 1 {"),
    ("U4", "same-pin-again", "updater", "            self.ask(left);\n        }\n        Ok(())",
     "            self.left = left;\n            self.step = Step::Login;\n        }\n        Ok(())"),
    ("U4", "types-without-consent", "updater", "if self.step != Step::Pin {",
     "if self.step != Step::Pin && self.step != Step::Few {"),
    ("G4", "untweaked-signing-key", "signing", "curve.sign_schnorr(&tweaked, digest)",
     "curve.sign_schnorr(secret, digest)"),
    ("G4", "ignores-failed-schnorr", "signing", "if !curve.verify_schnorr(&script[2..], digest, &raw) {",
     "if !curve.verify_schnorr(&script[2..], digest, &raw) && raw[0] == 0 {"),
    ("G4", "verifies-different-key", "signing", "verify_schnorr(&script[2..]", "verify_schnorr(&script[1..33]"),
    ("G4", "verifies-different-message", "signing", "verify_schnorr(&script[2..], digest,",
     "verify_schnorr(&script[2..], &[0; 32],"),
    ("G3", "accepts-missing-previous", "review", "Err(_) => require_all(file, TAP_INTERNAL_KEY),",
     "Err(_) => Ok(()),"),
    ("G3", "checks-one-previous", "review", "Some(_) => {}\n            None => return Err(Refusal::NoPreviousTransaction)",
     "Some(_) => return Ok(()),\n            None => return Err(Refusal::NoPreviousTransaction)"),
    ("G3", "witness-trailing-bytes", "review", "reader.finish()?;\n                Ok(output)", "Ok(output)"),
    # Input amounts
    ("input amounts", "ignores-previous-id", "review", "if txid != input.txid {",
     "if txid[0] != input.txid[0] {"),
    ("input amounts", "id-covers-witness", "transactions",
     "let body = reader.since(start);\n"
     "    let lock_time = read_end(&mut reader, has_witness, inputs)?;",
     "let lock_time = read_end(&mut reader, has_witness, inputs)?;\n"
     "    let body = &start[..start.len() - reader.rest().len() - 4];"),
    ("input amounts", "id-without-version", "transactions",
     "hasher.update(version);\n", "let _ = version;\n"),
    ("input amounts", "accepts-empty-witness", "transactions",
     "if !find_witness(reader, inputs)? {", "if !find_witness(reader, inputs)? && inputs > 1 {"),
    ("input amounts", "takes-any-flag", "wire", "&& self.rest[1] == 1;", "&& self.rest[1] >= 1;"),
    ("input amounts", "index-one-too-far", "transactions", "if wanted >= count {",
     "if wanted > count {"),
    ("input amounts", "takes-first-output", "transactions",
     "skip_outputs(reader, wanted)?;\n    let output = read_output(reader)?;",
     "let output = read_output(reader)?;\n    skip_outputs(reader, wanted)?;"),
    ("input amounts", "previous-has-trailing-bytes", "transactions",
     "let lock_time = reader.take(4)?;\n    reader.finish()?;", "let lock_time = reader.take(4)?;"),
    ("input amounts", "accepts-understated-amount", "review",
     "if output.amount != spent.amount || output.script != spent.script {",
     "if output.amount > spent.amount || output.script != spent.script {"),
    ("input amounts", "accepts-unusual-sighash", "review", "if sighash_type != expected {",
     "if sighash_type & 0x7f != expected {"),
    # PSBT files
    ("psbt", "ignores-duplicate-key", "psbt", "if has_key(reader.rest(), pair.key)? {",
     "if has_key(reader.rest(), pair.key)? && pair.kind == 0 {"),
    ("psbt", "misses-long-duplicate-keys", "psbt", "if pair.key == key {",
     "if pair.key == key && key.len() < 100 {"),
    ("psbt", "v0-global-tx-version", "psbt", "1, 0x02, 0x06", "1, 0x03, 0x06"),
    ("psbt", "v0-input-lock", "psbt", "0x0e, 0x12", "0x0e, 0x11"),
    ("psbt", "v0-output-script", "psbt", "0x03, 0x04", "0x03, 0x03"),
    ("psbt", "v2-version-three", "psbt",
     "value == [2, 0, 0, 0]", "value == [3, 0, 0, 0]"),
    ("psbt", "v2-unsigned-tx", "fields_v2",
     "if !find(map, 0)?", "if !find(map, 1)?"),
    ("psbt", "v2-optional-version", "fields_v2",
     "number(required(map, 0x02)?)", "optional(map, 0x02, 2)"),
    ("psbt", "v2-optional-count", "fields_v2",
     "byte(required(map, kind)?)?", "(match find(map, kind)? { Some(v) => byte(v)?, None => 1 })"),
    ("psbt", "v2-extra-count-byte", "fields_v2",
     "if value.len() != 1", "if value.is_empty()"),
    ("psbt", "v2-empty-list", "fields_v2",
     "if n == 0", "if n == 255"),
    ("psbt", "v2-one-too-many", "fields_v2",
     "if n > limit", "if n > limit + 1"),
    ("psbt", "v2-mutable-outputs", "fields_v2",
     "% 4 != 0", "% 2 != 0"),
    ("psbt", "v2-forgets-single", "fields_v2",
     "% 4 != 0", "% 8 != 0"),
    ("psbt", "v2-short-word", "fields_v2",
     "reader.u32()?", "reader.u64()? as u32"),
    ("psbt", "v2-long-txid", "fields_v2",
     "    reader.finish()?;\n    let vout", "    let vout"),
    ("psbt", "v2-optional-index", "fields_v2",
     "number(required(map, 0x0f)?)", "optional(map, 0x0f, 0)"),
    ("psbt", "v2-default-sequence", "fields_v2",
     "0x10, 0xffff_ffff", "0x10, 0xffff_fffe"),
    ("psbt", "v2-zero-height", "fields_v2",
     "0x12, 1, 499_999_999", "0x12, 0, 499_999_999"),
    ("psbt", "v2-low-time", "fields_v2",
     "0x11, 500_000_000", "0x11, 499_999_999"),
    ("psbt", "v2-last-height", "fields_v2",
     "height > self.height", "height != 0"),
    ("psbt", "v2-last-time", "fields_v2",
     "time > self.time", "time != 0"),
    ("psbt", "v2-conflicting-locks", "fields_v2",
     "if self.height_only {", "if !self.height_only {"),
    ("psbt", "v2-time-wins-tie", "fields_v2",
     "if self.time_only {", "if self.time_only || self.time != 0 {"),
    ("psbt", "v2-wrong-fallback", "fields_v2",
     "return Ok(fallback);", "return Ok(0);"),
    ("psbt", "v2-amount-width", "fields_v2",
     "reader.u64()?", "reader.u32()? as u64"),
    ("psbt", "v2-optional-script", "fields_v2",
     "required(map, 0x04)?", "match find(map, 0x04)? { Some(v) => v, None => &[] }"),
    ("digests", "v2-script-without-size", "digest",
     "        hash_length(&mut hasher, output.script.len() as u64);", ""),
    ("digests", "v2-compact-size-boundary", "digest",
     "if length < 0xfd", "if length <= 0xfd"),
    ("psbt", "accepts-version-1", "psbt", "0 => Ok(()),", "0 | 1 => Ok(()),"),
    ("psbt", "ignores-key-data", "psbt", "if pair.kind == kind && !pair.data.is_empty() {",
     "if pair.kind == kind && pair.data.len() > 1 {"),
    ("psbt", "takes-any-number-of-fields", "psbt",
     "while let Some(_) = read_pair(reader)? {\n        if count == MAX_FIELDS {",
     "while let Some(_) = read_pair(reader)? {\n        if count == 1000 {"),
    ("psbt", "one-field-less", "psbt", "MAX_FIELDS: usize = 40;", "MAX_FIELDS: usize = 39;"),
    ("psbt", "accepts-trailing-map", "psbt", "reader.finish()?;\n        // BIP-370", "// BIP-370"),
    ("psbt", "counts-output-maps-by-inputs", "psbt",
     "read_maps(&mut reader, transaction.output_count())?;",
     "read_maps(&mut reader, transaction.input_count())?;"),
    ("psbt", "input-is-the-next-one", "unsigned", "skip_input_list(&mut reader, i as u64)?;",
     "skip_input_list(&mut reader, i as u64 / 2)?;"),
    # Addresses
    ("A1", "version-0-without-length", "address",
     "0 if script.len() == 22 || script.len() == 34 => Some(0)", "0 => Some(0)"),
    ("A1", "old-checksum-for-taproot", "address",
     "encoder.finish(if version == 0 {", "encoder.finish(if version <= 1 {"),
    ("A1", "main-network", "address", "KEY_HASH: u8 = 0x6f;", "KEY_HASH: u8 = 0x00;"),
    ("A1", "script-hash-as-key-hash", "address",
     "base58_check(SCRIPT_HASH, &script[2..22], 35)", "base58_check(KEY_HASH, &script[2..22], 34)"),
    ("A1", "swapped-characters", "address", "qpzry9x8gf2tvdw0", "qpzry9x8gf2tvd0w"),
    ("A1", "ignores-last-bits", "address", "(program.len() * 8 + 4) / 5", "program.len() * 8 / 5"),
    # Digests
    ("digests", "signs-for-any-amount", "digest", "hasher.update(&amount.to_le_bytes());",
     "hasher.update(&(amount % (1 << 40)).to_le_bytes());"),
    ("digests", "prevouts-without-index", "digest",
     "hasher.update(&input.txid);\n        hasher.update(&input.vout.to_le_bytes());",
     "hasher.update(&input.txid);\n        hasher.update(&(input.vout as u16 as u32).to_le_bytes());"),
    ("digests", "another-sighash-type", "digest", "SIGHASH_ALL: u32 = 1;", "SIGHASH_ALL: u32 = 0x81;"),
    ("digests", "forgets-last-sequence", "digest",
     "for i in 0..transaction.input_count() {\n        hasher",
     "for i in 1..transaction.input_count() {\n        hasher"),
    ("digests", "digest-of-first-input", "review", "digest(file.transaction(), i,",
     "digest(file.transaction(), 0,"),
    ("G2", "wrong-digest-kind", "review", "if spent.key.path.taproot {", "if !spent.key.path.taproot {"),
    ("G2", "wrong-key-path-type", "review", "if taproot {\n        0", "if taproot {\n        1"),
    ("G2", "omits-all-amounts", "digest", "    msg.update(&spent.amounts);", ""),
    ("G2", "omits-all-scripts", "digest", "    msg.update(&spent.scripts);", ""),
    ("G2", "omits-legacy-program", "digest", "self.scripts.update(&hash160(&key.public_key));", ""),
    ("G2", "omits-output-key", "digest", "self.scripts.update(&key.tap_script);", ""),
    ("G2", "wrong-epoch", "digest", "msg.update(&[0, 0]);", "msg.update(&[1, 0]);"),
    ("G2", "wrong-tap-index", "digest", "msg.update(&index.to_le_bytes());", "msg.update(&0u32.to_le_bytes());"),
    ("G2", "wrong-tap-tag", "digest", 'b"TapSighash"', 'b"TapSigHash"'),
    ("G2", "wrong-script-length", "digest", "self.scripts.update(&[34]);", "self.scripts.update(&[32]);"),
    # Ownership and change
    ("O1", "compares-script-lengths", "keys", "script == pay_to(&key.public_key).as_slice()",
     "script.len() == pay_to(&key.public_key).len()"),
    ("O1", "pays-to-another-hash", "keys", "script[1] = 20;", "script[1] = 21;"),
    ("O1", "key-for-any-path", "keys", "if key.path == path && same_origin", "if key.path.change == path.change && same_origin"),
    ("O1", "any-key-for-the-path", "keys", "key.public_key.as_slice() == public_key",
     "key.public_key[1..] == public_key[1..]"),
    ("O1", "receiving-branch-is-change", "keys", "change: branch == 1,", "change: branch <= 1,"),
    ("O1", "accepts-main-network-path", "keys", "|| coin != HARDENED + 1", "|| coin > HARDENED + 1"),
    ("O1", "accepts-first-hardened-index", "keys", "|| index >= HARDENED", "|| index > HARDENED"),
    ("O1", "ignores-second-claim", "keys", "return Err(Refusal::TwoClaims);", "return Ok(Some(claim));"),
    ("O1", "hides-false-claim", "keys", "reason = Refusal::ScriptMismatch;", "return Ok(*key);"),
    ("O1", "misses-claims", "keys", "value.len() >= 4 &&", "value.len() == 24 &&"),
    ("O1", "ignores-merkle-root", "keys", " && pair.kind != 0x18", ""),
    ("O1", "allows-leaf-script", "keys", " && pair.kind != 0x15", ""),
    ("O1", "allows-script-signature", "keys", "pair.kind != 0x14 && ", ""),
    ("O1", "allows-output-tree", "keys", "pair.kind != 0x06", "pair.kind != 0x08"),
    ("O1", "allows-leaf-hash", "keys", "pair.value[0] != 0", "pair.value[0] > 1"),
    ("O1", "wrong-internal-key", "keys", "taproot && key == data", "taproot && key.len() == data.len()"),
    ("O1", "wrong-x-only-key", "keys", "&key.public_key[1..]", "&key.public_key[..32]"),
    ("O1", "wrong-tap-script", "keys", "script == key.tap_script.as_slice()", "script.len() == key.tap_script.len()"),
    ("O1", "wrong-tap-origin", "keys", "&pair.value[1..]", "&pair.value[..]"),
    ("O1", "purpose-crosses-fields", "keys", "purpose_number(taproot)", "purpose_number(false)"),
    # The fee
    ("fee", "misses-first-input", "review", "for i in 0..file.transaction().input_count() {\n        let spent = spent(",
     "for i in 1..file.transaction().input_count() {\n        let spent = spent("),
    ("fee", "refuses-zero-fee", "review", "if totals.all > total_in {",
     "if totals.all >= total_in {"),
    ("fee", "one-satoshi-too-many", "money", "2_100_000_000_000_000", "2_100_000_000_000_001"),
    ("fee", "sum-overflows", "money", "if amount > MAX_MONEY || total + amount > MAX_MONEY {",
     "if total + amount > MAX_MONEY {"),
    ("fee", "misses-some-duplicates", "review", "for j in 0..i {", "for j in 0..i / 2 {"),
    ("fee", "compares-ids-only", "review", " && one.vout == other.vout", ""),
    ("fee", "accepts-no-outputs", "review", "if file.transaction().output_count() == 0 {",
     "if file.transaction().input_count() == 0 {"),
    # What the user sees
    ("review", "shows-another-output", "review", "let output = file.transaction().output(i)?;",
     "let output = file.transaction().output(i / 2)?;"),
    ("review", "reads-another-map", "review", "let map = file.output_map(i)?;",
     "let map = file.output_map(0)?;"),
    ("review", "hides-payment-to-ourselves", "review", "Some(key) if limit.allows(key.path) =>",
     "Some(key) if limit.allows(key.path) || output.amount == 0 =>"),
    ("review", "shows-another-amount", "review", "amount: output.amount,\n        destination,",
     "amount: output.amount & 0xffff_ffff_ffff,\n        destination,"),
    ("review", "cuts-the-data", "review", "Destination::Data(&output.script[1..])",
     "Destination::Data(&output.script[output.script.len()..])"),
    ("review", "misses-first-output", "review", "for i in 0..file.transaction().output_count() {",
     "for i in 1..file.transaction().output_count() {"),
    # How far change may go
    ("L1", "change-in-another-account", "change",
     "path.change\n                    && same_account(path, account, taproot)", "path.change"),
    ("L1", "change-one-too-far", "change", "GAP: u64 = 100;", "GAP: u64 = 101;"),
    ("L1", "change-one-too-near", "change", "GAP: u64 = 100;", "GAP: u64 = 99;"),
    ("L1", "receiving-address-is-change", "change", "path.change\n                    && ", ""),
    ("L1", "account-of-first-input", "change", "_ => Accounts::Several,", "other => other,"),
    ("L1", "change-at-limit", "change", "path.index < 100_000", "path.index <= 100_000"),
    ("L1", "lowest-index-counts", "change", "if path.index > self.highest_index {",
     "if path.index < self.highest_index {"),
    ("L1", "last-input-counts", "review", "limit = limit.with_input(spent.key.path);",
     "limit = ChangeLimit::new().with_input(spent.key.path);"),
    # The totals
    ("totals", "ourselves-counted-as-change", "review", "                to_ourselves += output.amount;\n", ""),
    ("totals", "ourselves-counted-as-others", "review", "to_ourselves += output.amount;",
     "to_others += output.amount;"),
    ("totals", "data-not-counted", "review", "Destination::Data(_) => to_others += output.amount,",
     "Destination::Data(_) => {}"),
    ("totals", "sums-swapped", "review", "to_others: totals.to_others,\n            to_ourselves: "
     "totals.to_ourselves,", "to_others: totals.to_ourselves,\n            to_ourselves: "
     "totals.to_others,"),
    # Approval
    ("approval", "signs-when-rejected", "review", "Decision::Reject => Err(Refusal::Rejected),",
     "Decision::Reject => Ok(SigningRequest {\n                file: self.file,\n"
     "                wallet: self.wallet,\n                hashes: self.hashes,\n            }),"),
    ("approval", "request-has-public-field", "review",
     "pub struct SigningRequest<'a> {\n    hashes: SpentHashes,\n    file:", "pub struct SigningRequest<'a> {\n    hashes: SpentHashes,\n    pub file:"),
    ("approval", "review-can-be-copied", "review", "pub struct Review<'a> {",
     "#[derive(Clone)]\npub struct Review<'a> {"),
    # The signed file
    ("W2", "wrong-tap-signature-field", "signed", "map, &[0x13], encoded", "map, &[0x14], encoded"),
    ("W2", "extra-default-byte", "signed", "encoded, &[], out", "encoded, &[0], out"),
    ("W2", "short-schnorr", "signing", "stored.length = 64;", "stored.length = 63;"),
    ("W2", "ecdsa-for-taproot", "signing", "if key.path.taproot {", "if !key.path.taproot {"),
    ("W1", "copies-the-first-map", "signed", "let map = file.input_map(i)?;",
     "let map = file.input_map(0)?;"),
    ("W1", "signature-of-another-input", "signed", "&signatures[i].encoded[..length]",
     "&signatures[i / 2].encoded[..length]"),
    ("W1", "signature-for-another-type", "signed", "&[SIGHASH_ALL as u8]", "&[0x81]"),
    ("W1", "adds-a-second-signature", "signed", "if has_key(map, field_key)? {",
     "if has_key(map, field_key)? && field_key.len() > 1 {"),
    ("W1", "drops-the-outputs", "signed", "put(out, at, file.outputs)",
     "put(out, at, &file.outputs[..file.outputs.len() / 2])"),
    ("W1", "accepts-missing-signatures", "signed", "if signatures.len() != file",
     "if signatures.len() > file"),
    ("W1", "refuses-exact-room", "signed", "if bytes.len() > out.len() - at {",
     "if bytes.len() >= out.len() - at {"),
    ("W1", "writes-past-the-end", "signed", "if bytes.len() > out.len() - at {",
     "if bytes.len() > out.len() {"),
    ("W1", "accepts-longer-signature", "signed", "length > LONGEST {", "length > LONGEST + 1 {"),
    # The texts that the user reads
    ("X1", "amount-without-its-last-digit", "texts", "push_digits(&mut text, satoshis, 8);",
     "push_digits(&mut text, satoshis / 10, 7);"),
    ("X1", "amount-without-its-first-digit", "texts", "while rest > 0 {", "while rest > 9 {"),
    ("X1", "path-of-the-other-branch", "texts", 'if path.change { b"h/1/" }',
     'if path.change { b"h/0/" }'),
    ("X1", "half-bytes-swapped", "texts", "HEX[(byte >> 4) as usize]", "HEX[(byte & 15) as usize]"),
    ("X1", "last-character-lost", "texts", "if i < text.len() - start {",
     "if i + 1 < text.len() - start {"),
    # The pages
    ("T3", "delay-in-time-accepted", "review", "if sequence & 0x0040_0000 != 0 {", "if false {"),
    ("T3", "bit-31-alone-is-a-delay", "review", "if sequence >= 0x8000_0000 ||", "if sequence > 0x8000_ffff ||"),
    ("X2", "longest-length-is-none", "review", "let length = sequence % 65536;", "let length = sequence % 65535;"),
    ("X2", "shortest-delay-shown", "review", "if blocks > longest {",
     "if blocks != 0 && (longest == 0 || blocks < longest) {"),
    ("X2", "last-delay-shown", "review", "if blocks > longest {", "if blocks > 0 {"),
    ("X2", "delay-page-omitted", "pages", "5 if facts.delay != 0", "5 if false"),
    ("X2", "delay-of-one-block-omitted", "pages", "5 if facts.delay != 0", "5 if facts.delay > 1"),
    ("X2", "wrong-delay", "pages", "blocks as u64", "blocks as u64 + 1"),
    ("T3", "absolute-time-accepted", "review", "if lock >= 500_000_000 {", "if false {"),
    ("X2", "height-page-omitted", "pages", "4 if facts.lock_height != 0", "4 if false"),
    ("X2", "wrong-block-height", "pages", "height as u64", "height as u64 + 1"),
    ("X2", "address-cut-at-the-edge", "pages", "piece_count(to.as_bytes().len(), ADDRESS_ROW)",
     "to.as_bytes().len() / ADDRESS_ROW"),
    ("X2", "second-page-repeats-the-first", "pages", "let first = n * ROWS;", "let first = n * 0;"),
    ("X2", "row-shown-twice", "pages", "row(topic, first + 5),", "row(topic, first + 4),"),
    ("X2", "says-less-about-data", "pages", "2 + piece_count(data.len(), DATA_ROW)",
     "2 + piece_count(data.len(), DATA_ROW).min(4)"),
    ("X2", "last-output-left-out", "pages", "    if i < count {\n", "    if i + 1 < count {\n"),
    ("X2", "total-in-the-place-of-the-fee", "pages",
     '4 => fixed(b"Fee"),\n            _ => amount_text(fee),',
     '4 => fixed(b"Fee"),\n            _ => amount_text(others),'),
    ("X2", "calls-our-address-change", "pages",
     'Destination::OwnAddress(_, _) => push_all(&mut text, b": yourself")',
     'Destination::OwnAddress(_, _) => push_all(&mut text, b": change")'),
    # The warnings
    ("warnings", "warns-at-six-percent", "pages", "facts.fee * 20 > payments", "facts.fee * 17 > payments"),
    ("warnings", "counts-change-as-paid", "review", "Destination::Change(_) => {}",
     "Destination::Change(_) => payments += output.amount,"),
    ("warnings", "counts-self-with-payment", "review", "to_ourselves += output.amount;",
     "to_ourselves += output.amount;\n                payments += output.amount;"),
    ("warnings", "counts-data-as-paid", "review", "Destination::Data(_) => to_others += output.amount,",
     "Destination::Data(_) => {\n                to_others += output.amount;\n"
     "                payments += output.amount;\n            }"),
    ("warnings", "data-is-a-payment", "review", "Destination::Data(_) => to_others += output.amount,",
     "Destination::Data(_) => {\n                to_others += output.amount;\n"
     "                has_payment = true;\n            }"),
    ("warnings", "payment-of-zero-not-seen", "review", "has_payment = true;",
     "has_payment = has_payment || output.amount != 0;"),
    ("warnings", "our-address-not-seen", "review", "                has_own = true;\n", ""),
    ("warnings", "change-is-our-address", "review", "Destination::Change(_) => {}",
     "Destination::Change(_) => has_own = true,"),
    ("warnings", "no-self-fallback", "pages", "                facts.to_ourselves\n", "                0\n"),
    ("warnings", "no-word-about-our-address", "pages", "2 if facts.has_own =>",
     "2 if facts.has_own && facts.file.transaction().output_count() > 2 =>"),
    ("warnings", "says-nobody-is-paid", "pages", "3 if !facts.has_payment =>", "3 if facts.has_payment =>"),
    # The session
    ("X3", "approval-one-page-early", "session", "Key::Approve if self.position + 1 == self.count =>",
     "Key::Approve if self.position + 2 >= self.count =>"),
    ("X3", "next-key-skips-a-page", "session",
     "Key::Next if self.position + 1 < self.count => Answer::Reading(Session {\n"
     "                position: self.position + 1,",
     "Key::Next if self.position + 2 < self.count => Answer::Reading(Session {\n"
     "                position: self.position + 2,"),
    ("X3", "new-file-keeps-old-progress", "session", "        Session::new(review)\n",
     "        let position = self.position;\n        let new = Session::new(review)?;\n"
     "        Ok(Session {\n            position: if position < new.count { position } else { 0 },\n"
     "            ..new\n        })\n"),
    ("X3", "starts-at-the-last-page", "session", "position: 0,", "position: count - 1,"),
    ("X3", "always-the-same-page", "session", "self.review.page(self.position)", "self.review.page(0)"),
    ("X3", "back-key-approves", "session", "Key::Back if self.position > 0 => Answer::Reading(Session {\n"
     "                position: self.position - 1,\n                ..self\n            }),",
     "Key::Back if self.position > 0 => match self.review.decide(Decision::Approve) {\n"
     "                Ok(request) => Answer::Approved(request),\n"
     "                Err(_) => Answer::Cancelled,\n            },"),
    ("X3", "session-has-public-fields", "session", "    position: usize,\n    count: usize,",
     "    pub position: usize,\n    count: usize,"),
    ("X3", "approval-without-a-session", "review", "pub(crate) fn decide(", "pub fn decide("),
    ("B1", "joins-files-with-other-counts", "joining",
     "self.total == header.total && self.encoding", "self.total != 1296 && self.encoding"),
    ("B1", "joins-parts-of-two-encodings", "joining",
     "self.total == header.total && self.encoding == header.encoding", "self.total == header.total"),
    ("B1", "takes-other-bytes-for-a-part", "joining", "            same = false;", "            same = i < size;"),
    ("B1", "file-with-a-part-missing", "joining", "self.missing() != 0", "self.missing() > 1"),
    ("B1", "last-part-at-the-wrong-place", "joining", "(header.total - 1) * size, self.last",
     "header.index * size, self.last"),
    ("B1", "new-file-keeps-old-parts", "joining", "        self.seen = [false; MAX_PARTS];",
     "        self.seen[0] = false;"),
    ("B1", "last-part-longer-than-the-others", "joining", "(self.size == 0 || size <= self.size)", "true"),
    ("B1", "file-too-large-for-the-memory", "joining", "size <= MAX_JOINED / header.total",
     "size <= MAX_JOINED"),
    ("B1", "digits-of-the-header-swapped", "bbqr", "36 * high as usize + low as usize",
     "36 * low as usize + high as usize"),
    ("B1", "bits-behind-the-end-ignored", "bbqr", " && last % (1 << (bits % 8)) == 0", ""),
    ("B1", "letters-that-are-no-digits", "bbqr", "            good = false;", "            good = good && i > 0;"),
    ("B1", "writes-one-letter-less", "splitting", "(data.len() * 8 + 4) / 5", "data.len() * 8 / 5"),
    ("B1", "writes-every-part-as-the-first", "splitting", "out[7] = BASE_36[index % 36];",
     "out[7] = BASE_36[index % 1];"),
    ("B1", "end-of-the-file-lost", "splitting", "&self.file[start..]", "&self.file[start..start + 1]"),
]
CONTROL = ("none", "control", None, None, None)
assert len({fault[1] for fault in FAULTS}) == len(FAULTS), "two faults have one name"
PRIVACY = {"message-public", "request-has-public-field", "review-can-be-copied", "session-has-public-fields",
           "approval-without-a-session"}

SIGNER = Path(sys.argv[1])
WORK = SIGNER / ".work" / "faults"
# All theorems are in these files.
THEOREMS = [file.stem for file in (SIGNER / "proofs" / "OxivaultSigner").glob("*Theorems.lean")]
assert len(THEOREMS) == 2
CAUGHT = SIGNER / "scripts" / "faults.caught"


def build(proofs, first=None):
    """Builds the theorems, and before them the module that is likely to fail. The first failed proof
    is enough, so it ends the build."""
    if first and first not in THEOREMS:
        built, output = build_module(proofs, f"OxivaultSigner.Proofs.{first}")
        if not built and failed_proof(output, proofs):
            return built, output
    return build_module(proofs, *(f"OxivaultSigner.{name}" for name in THEOREMS))


def build_module(proofs, *modules):
    with subprocess.Popen(["lake", "build", *modules], cwd=proofs, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          start_new_session=True) as lake:
        lines = []
        for line in lake.stdout:
            lines.append(line)
            if failed_proof(line, proofs):
                os.killpg(lake.pid, signal.SIGKILL)
                break
    return lake.returncode == 0, "".join(lines)


def caught():
    """Which proof caught a fault the last time, as `Module.name`."""
    return dict(line.split() for line in CAUGHT.read_text().splitlines())


def run(command, cwd, **env):
    done = subprocess.run(command, cwd=cwd, env={**os.environ, **env}, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return done.returncode == 0, done.stdout


def failed_proof(output, proofs):
    """The first theorem or lemma that no longer checks, as `Module.name`."""
    for file, line in re.findall(r"error: (OxivaultSigner/(?:Proofs/\w+|\w*Theorems)\.lean):(\d+):",
                                 output):
        names = re.findall(r"^(?:private )?(?:theorem|def|structure) (\S+)", "\n".join(
            (proofs / file).read_text().splitlines()[:int(line)]), re.M)
        return f"{Path(file).stem}.{names[-1]}" if names else file
    return None


def generated(proofs):
    folder = proofs / "OxivaultSigner" / "Generated"
    return {file.name: file.read_bytes() for file in folder.iterdir()}


def plant(core, file, old, new):
    source = core / "src" / f"{file}.rs"
    text = source.read_text()
    count = text.count(old)
    if count != 1:
        return f"the text to change occurs {count} times"
    source.write_text(text.replace(old, new))
    return None


def check(fault):
    rule, name, file, old, new = fault
    here = WORK / name
    core, proofs = here / "core", here / "proofs"
    shutil.copytree(SIGNER / "core", core, ignore=shutil.ignore_patterns("target"))
    shutil.copytree(SIGNER / "proofs", proofs, ignore=shutil.ignore_patterns("packages"),
                    symlinks=True)
    (proofs / ".lake" / "packages").symlink_to(SIGNER / "proofs" / ".lake" / "packages")
    (here / ".deps").symlink_to(SIGNER / ".deps")
    if file and (reason := plant(core, file, old, new)):
        return rule, name, False, reason, "-"

    target = {"CARGO_TARGET_DIR": str(here / "target")}
    compiles, output = run(["cargo", "check", "--quiet", "--locked"], core, **target)
    if not compiles:
        return rule, name, False, "does not compile\n" + output, "-"
    tests, _ = run(["cargo", "test", "--quiet", "--locked", "--lib"], core, **target)
    private, _ = run(["cargo", "test", "--quiet", "--locked", "--doc"], core, RUSTC_BOOTSTRAP="1",
                     **target)
    translated, output = run(["sh", str(SIGNER / "scripts" / "translate.sh"), str(core),
                              str(proofs / "OxivaultSigner" / "Generated")], SIGNER)
    if not translated:
        return rule, name, False, "does not translate\n" + output, "-"
    built, output = build(proofs, caught().get(name, "").split(".")[0])
    proof = None if built else failed_proof(output, proofs)

    noticed = "pass" if tests else "fail"
    if file is None:
        same = generated(proofs) == generated(SIGNER / "proofs")
        good = built and private and tests and same
        return rule, name, good, "everything passes" if good else "control fails\n" + output, noticed
    if name in PRIVACY:
        good = built and not private
        return rule, name, good, "privacy check" if good else "SURVIVED\n" + output, noticed
    if proof:
        return rule, name, True, proof, noticed
    return rule, name, False, "SURVIVED" if built else "no proof failed\n" + output, noticed


def check_and_clear(fault):
    try:
        return check(fault)
    finally:
        shutil.rmtree(WORK / fault[1], ignore_errors=True)


def check_fit():
    """Plant each fault and check the changed crate without translating it."""
    began = time.monotonic()
    WORK.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="fault-fit.", dir=WORK.parent) as tmp:
        def fits(fault):
            _, name, file, old, new = fault
            here = Path(tmp) / name
            core = here / "core"
            shutil.copytree(SIGNER / "core", core, ignore=shutil.ignore_patterns("target"))
            if reason := plant(core, file, old, new):
                return name, reason
            compiles, output = run(["cargo", "check", "--quiet", "--locked"], core,
                                   CARGO_TARGET_DIR=str(here / "target"))
            return name, "" if compiles else output or "cargo gave no reason"

        failed = 0
        with ThreadPoolExecutor(min(6, int(os.environ.get("JOBS", "6")))) as pool:
            for name, reason in pool.map(fits, FAULTS):
                if reason:
                    print(f"FAIL {name}: {reason}", flush=True)
                    failed += 1
    print(f"{len(FAULTS) - failed} of {len(FAULTS)} planted faults compile in "
          f"{time.monotonic() - began:.0f} s")
    sys.exit(bool(failed))


def main():
    began = time.time()
    wanted = sys.argv[2:]
    if wanted == ["--fit"]:
        check_fit()
    record = wanted == ["--record"]
    if record:
        wanted = []
    chosen = [f for f in [CONTROL, *FAULTS] if not wanted or f[1] in wanted]
    if WORK.exists():
        shutil.rmtree(WORK)
    WORK.mkdir(parents=True)
    print(f"{'rule':14} {'fault':32} {'Rust tests':10} caught by")
    results = []
    with ThreadPoolExecutor(int(os.environ.get("JOBS", "8"))) as pool:
        for rule, name, good, how, noticed in pool.map(check_and_clear, chosen):
            print(f"{rule:14} {name:32} {noticed:10} {how if good else 'NOT CAUGHT: ' + how}",
                  flush=True)
            results.append((rule, name, good, how))
    bad = [r for r in results if not r[2]]
    faults = [r for r in results if r[1] != "control"]
    print(f"{sum(r[2] for r in faults)} of {len(faults)} faults caught in {time.time() - began:.0f} s")
    if record and not bad:
        proofs = [(name, how) for _, name, _, how in faults if name not in PRIVACY]
        CAUGHT.write_text("".join(f"{name} {how}\n" for name, how in sorted(proofs)))
    shutil.rmtree(WORK)
    sys.exit(bool(bad) or not results)


main()
