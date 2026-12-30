#!/bin/sh
# regtest.sh: builds the command-line signer, and has Bitcoin Core accept what it signs, on a private
# chain that exists only for this test. See regtest.py.
# Set SHARED_JOURNEY_FILES to a folder to keep the shared-wallet fixtures for both emulators.
set -eu
. "$(dirname "$0")/env.sh"
cd "$SIGNER/cli"
cargo build --quiet --release --locked --target-dir "$SIGNER/.work/cli"
python3 "$SIGNER/scripts/regtest.py" "$SIGNER/.work/cli/release/oxivault-signer" "$@"
