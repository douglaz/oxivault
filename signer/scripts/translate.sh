#!/bin/sh
# translate.sh [CRATE_DIR OUT_DIR]: Rust to Lean, through Charon and Aeneas.
# The defaults write the committed translation.
set -eu
. "$(dirname "$0")/env.sh"
CRATE=${1:-$SIGNER/core}
OUT=${2:-$SIGNER/proofs/OxivaultSigner/Generated}
WORK=$(mktemp -d "${TMPDIR:-/tmp}/signer-translate.XXXXXX")
trap 'rm -r -- "$WORK" "$LOGS"' EXIT

(cd "$CRATE" && CARGO_TARGET_DIR=$WORK/target \
  charon cargo --preset=aeneas --dest-file "$WORK/Generated.llbc") >"$WORK/log" 2>&1 \
  || { cat "$WORK/log" >&2; exit 1; }
# On one core Aeneas is as fast as on all of them, and leaves the rest to the other parts.
taskset -c "$(( $$ % $(nproc) ))" \
  aeneas -backend lean -loops-to-rec -namespace core_rs -no-progress-bar \
    "$WORK/Generated.llbc" -dest "$WORK/out" >"$WORK/log" 2>&1 \
  || { cat "$WORK/log" >&2; exit 1; }
# Aeneas writes a hole or an axiom for what it cannot translate. Neither may pass.
if grep -nE '\[.*Error.*\]' "$WORK/log" || grep -nwE 'sorry|axiom|opaque' "$WORK/out/Generated.lean"; then
  echo "the translation is incomplete" >&2; exit 1
fi
python3 "$SIGNER/scripts/proof-source.py" "$WORK/out"
mkdir -p "$OUT"
python3 "$SIGNER/scripts/split.py" "$WORK/out/Generated.lean" "$OUT"
