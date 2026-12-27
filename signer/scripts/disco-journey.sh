#!/bin/sh
# disco-journey.sh PANEL WHAT MODE, or faults WHAT [PANEL]: one of the journeys of disco.sh, which sets the
# variables. It says in a line how it went, and what the journey said is in a file beside its pictures.
set -u
journeys=$(cd "$(dirname "$0")/../journeys/disco" && pwd)
name=$1-$2${3:+-$3}
folder=$DISCO_OUT/$name
case "$1 $2 ${3:-}" in
  "faults trial "*) set -- faults.py "$folder" ;;
  "faults signer "*) set -- signer_faults.py "$folder" "$3" "$DISCO_TOOLS" ;;
  *" signer payments") set -- ../../scripts/payments.py "$DISCO_TOOLS/oxivault-signer" "$DISCO_OUT/payments" \
    python3 "$journeys/signer.py" "$1" "$DISCO_IMAGES/signer.bin" "$DISCO_TOOLS" "$folder" ;;
  *" signer "*) set -- signer.py "$1" "$DISCO_IMAGES/signer.bin" "$DISCO_TOOLS" "$folder" "$3" ;;
  *) set -- journey.py "$folder" "$1" "$DISCO_IMAGES/trial.bin" "$3" ;;
esac
script=$1; shift
began=$(date +%s)
python3 "$journeys/$script" "$@" >"$folder.log" 2>&1
code=$?
seconds=$(($(date +%s) - began))
if [ $code = 0 ]; then
  echo "ok    $name (${seconds}s)"
else
  echo "FAIL  $name (${seconds}s, exit $code)"
  tail -n 40 "$folder.log"
  exit 1
fi
