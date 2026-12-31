#!/bin/sh
# factory.sh [FOLDER] | factory.sh mk4 [FOLDER]: the road from the soldering line to a unit with a PIN, by the official firmware's own
# tests and menus. Leaves its states in FOLDER, for journeys.sh. Takes long, and goes on where it stopped.
set -eu
. "$(dirname "$0")/env.sh"
case ${1:-} in
  mk4)
    shift
    command=factory-mk4
    archive=2026-09-30T2026-v5.6.3-mk-coldcard-factory.dfu
    STATES=${1:-$SIGNER/.deps/states/mk4}
    OUT=$SIGNER/.work/factory-mk4
    sh "$SIGNER/scripts/emulator.sh" mk4
    ;;
  *)
    command=factory
    archive=2026-09-30T2025-v1.5.3Q-q1-coldcard-factory.dfu
    STATES=${1:-$SIGNER/.deps/states}
    OUT=$SIGNER/.work/factory
    ;;
esac
mkdir -p "$STATES"
STATES=$(cd "$STATES" && pwd)
cd "$SIGNER/journeys"
cargo build --quiet --locked --release --target-dir "$SIGNER/.work/journeys-build"
"$SIGNER/.work/journeys-build/release/journeys" "$command" \
  "$SIGNER/.deps/official/$archive" "$OUT" "$STATES"
