#!/bin/sh
# cube.sh [FOLDER]: reproduce the Cube trial and replay the Cube journeys.
set -eu
SIGNER_SHELL=disco
. "$(dirname "$0")/env.sh"
out=${1:-$SIGNER/.work/cube}
mkdir -p "$out"
out=$(cd "$out" && pwd)
out=$(mktemp -d "$out/run.XXXXXX")
reference=$out/krux.bin
sh "$SIGNER/scripts/cube-release.sh" "$reference"
printf 'Maix Cube evidence in %s\n' "$out"
second="$LOGS/second/signer"
mkdir -p "$second"
tar -C "$SIGNER" --exclude target -c cube files scripts screen/font | tar -C "$second" -x
CUBE_TARGET="$LOGS/a" sh "$SIGNER/scripts/cube-image.sh" "$out/images"
CUBE_TARGET="$LOGS/b" sh "$second/scripts/cube-image.sh" "$out/rebuilt"
cmp "$out/images/trial.bin" "$out/rebuilt/trial.bin"
sha256sum "$out/images/trial.bin"
for journey in judge-card judge-camera trial-card no-card deny silent-power hung-panel hung-card clock resets; do
  case $journey in
    judge-*) source=$reference ;;
    *) source=$out/images/trial.bin ;;
  esac
  start "$journey" python3 "$SIGNER/journeys/cube/verify.py" "$journey" "$source" "$out/$journey"
  finish
done
start interruptions python3 "$SIGNER/journeys/cube/interruptions.py" "$out/images/trial.bin" "$out/interruptions"
finish
start there-back python3 "$SIGNER/journeys/cube/back.py" "$reference" "$out/images/trial.bin" "$out/restore"
finish
start faults env SIGNER_CACHE="$SIGNER_CACHE" python3 "$SIGNER/journeys/cube/faults.py" "$out/faults" \
  flash otp colors axes double-press unbounded-wait second-hart watchdog panel-off panel-reset no-confirmation pll-unlocked mtime-divider
finish
