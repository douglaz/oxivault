#!/bin/sh
# payments.sh OUT JOURNEY...: Bitcoin Core on a private chain makes payments, the emulated device signs them,
# and Core mines them. JOURNEY... is the start of the command for a journey, as in journeys.sh. See
# payments.py.
set -eu
# ZBar and the reference BBQr reader are only needed for the Q's QR files.
if [ "${3:-}" != go-mk4 ]; then SIGNER_SHELL=window; fi
. "$(dirname "$0")/env.sh"
cd "$SIGNER/cli"
cargo build --quiet --release --locked --target-dir "$SIGNER/.work/cli"
python3 "$SIGNER/scripts/payments.py" "$SIGNER/.work/cli/release/oxivault-signer" "$@"
