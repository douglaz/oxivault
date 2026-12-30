#!/bin/sh
# faults.sh [NAME...]: puts one deliberate fault at a time into a copy of the Rust, and shows that
# the proofs then fail. See faults.py for the list.
set -eu
. "$(dirname "$0")/env.sh"
result=0
python3 "$SIGNER/scripts/faults.py" "$SIGNER" "$@" || result=$?
# The full gate runs the independent shared-wallet comparisons as well.
if [ "$#" -eq 0 ] || [ "$*" = --fit ]; then
  python3 "$SIGNER/scripts/shared_faults.py" "$@" || result=$?
fi
if [ "$*" = --fit ]; then
  python3 "$SIGNER/scripts/faults_fit.py" || result=$?
fi
exit "$result"
