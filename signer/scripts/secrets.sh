#!/bin/sh
# secrets.sh: looks for branches and memory indexes that depend on a secret, in the release build for
# x86-64. See compare/examples/secrets.rs.
set -eu
. "$(dirname "$0")/env.sh"
cd "$SIGNER/compare"
cargo build --quiet --release --locked --example secrets \
  --target-dir "$SIGNER/.work/secrets"
check() { valgrind --quiet --error-exitcode=9 "$SIGNER/.work/secrets/release/examples/secrets" "$@"; }
(cd "$SIGNER/simulator" && cargo run --quiet --release --locked --example files \
  --target-dir "$SIGNER/.work/secrets" -- "$LOGS")
check "$LOGS/tap-1.psbt"
code=0
check leak >"$LOGS/leak" 2>&1 || code=$?
if [ "$code" != 9 ] || ! grep -q "uninitialised value" "$LOGS/leak"; then
  cat "$LOGS/leak" >&2
  echo "expected valgrind to report the deliberate leak (exit 9), got $code" >&2
  exit 1
fi
echo "a deliberate leak is reported"
echo "no branch and no memory index depends on a secret"
