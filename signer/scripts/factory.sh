#!/bin/sh
# factory.sh [FOLDER]: the road from the soldering line to a unit with a PIN, by the official firmware's own
# tests and menus. Leaves its states in FOLDER, for journeys.sh. Takes long, and goes on where it stopped.
set -eu
. "$(dirname "$0")/env.sh"
STATES=${1:-$SIGNER/.deps/states}
mkdir -p "$STATES"
STATES=$(cd "$STATES" && pwd)
cd "$SIGNER/journeys"
cargo build --quiet --locked --release --target-dir "$SIGNER/.work/journeys-build"
"$SIGNER/.work/journeys-build/release/journeys" factory \
  "$SIGNER/.deps/official/2026-09-30T2025-v1.5.3Q-q1-coldcard-factory.dfu" "$SIGNER/.work/factory" "$STATES"
