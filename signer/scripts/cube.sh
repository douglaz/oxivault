#!/bin/sh
# cube.sh [FOLDER]: everything about the Maix Cube: two equal builds of both images, and the journeys of the trial
# and of the signer, with their faults. JOBS says how many emulated boards of the signer run side by side.
# With SHARED_JOURNEY_FILES from regtest.sh, also takes a shared wallet through the signer.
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
tar -C "$SIGNER" --exclude target -c buttons card core cube curve files maix q screen scripts sight specter | tar -C "$second" -x
CUBE_TARGET="$LOGS/a" sh "$SIGNER/scripts/cube-image.sh" "$out/images"
CUBE_TARGET="$LOGS/b" sh "$second/scripts/cube-image.sh" "$out/rebuilt"
for image in trial signer; do
  cmp "$out/images/$image.bin" "$out/rebuilt/$image.bin"
done
sha256sum "$out/images/trial.bin" "$out/images/signer.bin"

sh "$SIGNER/scripts/sight.sh"

# What the journeys of the signer compare with: the command line, and the files that it signs. And what draws the
# codes before the camera.
tools=$out/tools
mkdir -p "$tools/files"
(cd "$SIGNER/cli" && cargo build --quiet --release --locked --target-dir "$LOGS/cli")
cp "$LOGS/cli/release/oxivault-signer" "$tools"
(cd "$SIGNER/simulator" && cargo run --quiet --release --locked --target-dir "$LOGS/files" --example files -- "$tools/files")
(cd "$SIGNER/sight" && cargo build --quiet --release --locked --example pictures --target-dir "$SIGNER/.work/sight")
cp "$SIGNER/.work/sight/release/examples/pictures" "$tools"
signing="$SIGNER/journeys/cube/signing.py"
# The longest come first, so that all end at about the same time. An end is that of the wallet, of typed words, of
# new words from dice or of a shared wallet, of words from a code, of a part of their code, each on the display, or
# after the check of a backup.
start signer python3 "$signing" "$out/images/signer.bin" "$tools" "$out/signer" ${SHARED_JOURNEY_FILES:+shared} \
  message pulled receiving presses buttons typing refusals new-words accounts files hands-on \
  leave-wallet-forget leave-wallet-quiet leave-wallet-off leave-wallet-silent leave-wallet-crash leave-wallet-hang \
  leave-typed-quiet leave-typed-crash leave-typed-hang leave-typed-reset leave-dice-quiet leave-dice-reset \
  leave-dice-crash leave-shared-forget leave-shared-quiet leave-shared-silent \
  codes leave-scan-quiet leave-scan-crash leave-scan-reset \
  words-codes leave-code-quiet leave-code-crash leave-part-quiet leave-part-crash leave-backup-forget leave-backup-off \
  power-0 power-3 power-4 power-6 power-8 \
  times-tap-1 times-time-2-2-0 times-time-20-2-0 times-time-64-2-0 times-tap-64 times-time-64-64-0
finish
start payments python3 "$SIGNER/scripts/payments.py" "$tools/oxivault-signer" "$out/payments" \
  python3 "$signing" "$out/images/signer.bin" "$tools" "$out/device"
finish
start signer-faults python3 "$SIGNER/journeys/cube/signer_faults.py" "$out/signer-faults" "$tools"
finish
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
start there-back python3 "$SIGNER/journeys/cube/back.py" "$reference" "$out/images/trial.bin" "$out/images/signer.bin" "$out/restore"
finish
start faults env SIGNER_CACHE="$SIGNER_CACHE" python3 "$SIGNER/journeys/cube/faults.py" "$out/faults" \
  flash otp colors axes double-press unbounded-wait second-hart watchdog panel-off panel-reset no-confirmation pll-unlocked mtime-divider
finish
