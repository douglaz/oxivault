#!/bin/sh
# journeys-mk4.sh STATES PICTURES [JOURNEY...]: exercise the Mk4 trial on the PIN-ready stock unit.
set -eu
. "$(dirname "$0")/env.sh"
STATES=$1 PICTURES=$2
shift 2
mkdir -p "$PICTURES"
sh "$SIGNER/scripts/emulator.sh" mk4
cargo build --quiet --locked --release --manifest-path "$SIGNER/journeys/Cargo.toml" \
  --target-dir "$SIGNER/.work/journeys-build"
go=$SIGNER/.work/journeys-build/release/journeys
images=$SIGNER/.work/images-mk4
archive=$SIGNER/.deps/official/2026-09-30T2026-v5.6.3-mk-coldcard
"$SIGNER/.work/image/release/oxivault-signer-image" --mk4 make \
  "$images/trial.elf" "$images/second-trial.dfu" 3.0.1 20261225000000

# States made from another trial, official firmware or unit are of no use to this one.
made=$(cat "$images/trial.dfu" "$archive.dfu" "$STATES/6-pin.state" | sha256sum)
if [ "$(cat "$STATES/made-from" 2>/dev/null)" != "$made" ]; then
  rm -f -- "$STATES/trial.state" "$STATES/updater.state" "$STATES/question.state"
  echo "$made" >"$STATES/made-from"
fi

journey_script='
name=$6
"$0" go-mk4 "$1-factory.dfu" "$1.dfu" "$2" "$3" "$4/$name" "$name" >"$4/$name.log" 2>&1 && code=0 || code=$?
echo "$name: exit $code"
if [ "$code" != 0 ] || grep -q "^FAIL" "$4/$name.log"; then
  tail -n 35 "$4/$name.log" >&2
  exit 1
fi
'
one() {
  sh -c "$journey_script" "$go" "$archive" "$images" "$STATES" "$PICTURES" -- "$1"
}
case "$*" in
  there | checkpoints) one "$1"; exit ;;
esac
if [ ! -f "$STATES/question.state" ]; then
  if [ -f "$STATES/trial.state" ]; then one checkpoints; else one there; fi
fi
if [ $# = 0 ]; then
  set -- back usb again broken-panic broken-hang broken-stack broken-blank refused wrong-board trial
  for point in $(seq 0 $(($("$go" cuts) - 1))); do set -- "$@" "cut-$point"; done
  for part in $(seq 0 5); do set -- "$@" "wrong-$part"; done
fi
printf '%s\n' "$@" | xargs -n 1 -P "${JOBS:-6}" sh -c "$journey_script" \
  "$go" "$archive" "$images" "$STATES" "$PICTURES" --
