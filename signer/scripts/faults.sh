#!/bin/sh
# faults.sh [NAME...]: puts one deliberate fault at a time into a copy of the Rust, and shows that
# the proofs then fail. See faults.py for the list.
set -eu
. "$(dirname "$0")/env.sh"
python3 "$SIGNER/scripts/faults.py" "$SIGNER" "$@"
