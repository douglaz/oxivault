#!/bin/sh
# Prepares the Lean dependencies from Mathlib's published build cache and builds Aeneas.
# Run inside `nix develop ./signer`. Needs the network. Safe to run again.
set -eu
. "$(dirname "$0")/env.sh"

mkdir -p "$SIGNER/.deps"
exec 9>"$SIGNER/.deps/setup.lock"
flock 9

LEAN_DEPS=$SIGNER/.deps/aeneas-lean
if [ "$(cat "$LEAN_DEPS/.ready" 2>/dev/null || true)" != "$AENEAS_LEAN" ]; then
  rm -rf -- "$LEAN_DEPS"
  cp -r "$AENEAS_LEAN" "$LEAN_DEPS"
  chmod -R u+w "$LEAN_DEPS"
fi
rm -f -- "$LEAN_DEPS/.ready"

# Shallow clones at the exact revisions in the manifest; lake would fetch full histories.
PACKAGES=$SIGNER/proofs/.lake/packages
mkdir -p "$PACKAGES"
jq -r '.packages[] | select(.type == "git") | "\(.name) \(.url) \(.rev)"' \
  "$LEAN_DEPS/lake-manifest.json" | while read -r name url rev; do
  dir=$PACKAGES/$name
  if [ "$(git -C "$dir" rev-parse HEAD 2>/dev/null || true)" != "$rev" ]; then
    git init -q "$dir"
    git -C "$dir" remote add origin "$url" 2>/dev/null || true
    git -C "$dir" fetch -q --depth 1 origin "$rev"
    rm -rf -- "$dir/.lake/build"
    git -C "$dir" checkout -q --detach FETCH_HEAD
    test "$(git -C "$dir" rev-parse HEAD)" = "$rev"
  fi
done

cd "$SIGNER/proofs"
lake exe cache get

# The proofs are checked against these compiled libraries, so only the ones that we used before are taken:
# everything that Lean reads. The traces and the hashes beside them are left out. They only tell Lake what
# to build again, and it writes some of them anew.
cd "$PACKAGES"
find . -path '*/.lake/build/lib/*' ! -type f ! -type d >"$LOGS/links"
if [ -s "$LOGS/links" ]; then
  echo "Lean's prebuilt libraries hold links" >&2; exit 1
fi
find . -path '*/.lake/build/lib/*' -type f ! -name '*.trace' ! -name '*.hash' -print0 >"$LOGS/names"
LC_ALL=C sort -z -o "$LOGS/names" "$LOGS/names"
xargs -0 sha256sum <"$LOGS/names" >"$LOGS/files"
sha256sum <"$LOGS/files" >"$LOGS/libraries"
diff "$SIGNER/proofs/libraries.sha256" "$LOGS/libraries" || {
  echo "Lean's prebuilt libraries are not the ones of proofs/libraries.sha256." >&2
  echo "If an earlier run was cut off, \"lake exe cache get!\" in signer/proofs unpacks them again." >&2; exit 1
}

cd "$SIGNER/proofs"
lake --no-build build @mathlib/Mathlib

began=$(date +%s)
lake build @aeneas
printf '%s\n' "$AENEAS_LEAN" >"$LEAN_DEPS/.ready"
echo "Aeneas' library is built, in $(( $(date +%s) - began )) s"
