#!/bin/sh
# Checks the axioms behind every declaration, that no proof uses a forbidden shortcut, and that the
# public functions match the inventory. The lists have the same order on every machine.
set -eu
. "$(dirname "$0")/env.sh"
cd "$SIGNER/proofs"
python3 "$SIGNER/scripts/proof-source.py" "$SIGNER"
# A row of quoted seed words is no proof, and "admit" is one of them.
code=0
grep -rnwE 'sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|bv_decide|skipKernelTC' \
  OxivaultSigner OxivaultSigner.lean >"$LOGS/words" || code=$?
# 0 and 1 say whether a word was found. Anything else is a file that could not be read.
if [ $code -gt 1 ]; then
  echo "the proofs could not be searched" >&2; exit 1
fi
code=0
grep -vE '^OxivaultSigner/Spec/WordList\.lean:[0-9]+:  "[a-z ]+"[],]$' "$LOGS/words" || code=$?
# Only 1 says that nothing is left.
if [ $code != 1 ]; then
  echo "forbidden word in the proofs" >&2; exit 1
fi
# The full gate checks the modules in this list again.
find OxivaultSigner -name '*.lean' | sed 's/\.lean$//; s|/|.|g; s/^/import /' | LC_ALL=C sort >"$LOGS/modules"
LC_ALL=C sort OxivaultSigner.lean | diff - "$LOGS/modules" || { echo "a module is not listed" >&2; exit 1; }
lean=$(command -v lean)
case $lean in /*) ;; *) echo "Lean does not have an absolute path" >&2; exit 1 ;; esac
if ! lake env "$lean" Audit.lean >"$LOGS/audit" 2>&1; then
  cat "$LOGS/audit" >&2
  exit 1
fi
echo "Each public function below is covered by T1, G1, R1, U1, Dice D1, S1–S6 or the shared accessor proofs (shared_accessors, descriptor_child, wallet_fingerprint_spec, request_digest)." >>"$LOGS/audit"
cat OxivaultSigner/Generated/*.lean | grep -B3 'Visibility: public' | grep -o '\[oxivault_signer_core::.*\]:' |
  LC_ALL=C sort >>"$LOGS/audit"
diff -u audit.expected "$LOGS/audit"
