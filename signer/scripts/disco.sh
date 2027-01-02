#!/bin/sh
# disco.sh [FOLDER]: everything about the STM32F469I-DISCO: two equal builds of both images, and the journeys of
# the trial and of the signer, with their faults. JOBS says how many emulated boards run side by side.
# With SHARED_JOURNEY_FILES from regtest.sh, also takes a shared wallet through the signer.
set -eu
SIGNER_SHELL=disco
. "$(dirname "$0")/env.sh"
out=${1:-$SIGNER/.work/disco}
mkdir -p "$(dirname "$out")"
if ! mkdir "$out" 2>/dev/null; then
  out=$(mktemp -d "$out/run.XXXXXX")
fi
out=$(cd "$out" && pwd)
printf 'Discovery evidence in %s\n' "$out"
second="$LOGS/second/signer"
mkdir -p "$second"
tar -C "$SIGNER" --exclude target -c card core curve disco files q screen scripts specter touch | tar -C "$second" -x
DISCO_TARGET="$LOGS/build-a" sh "$SIGNER/scripts/disco-image.sh" "$out/images"
DISCO_TARGET="$LOGS/build-b" sh "$second/scripts/disco-image.sh" "$out/rebuilt"
for image in trial signer; do
  cmp "$out/images/$image.bin" "$out/rebuilt/$image.bin"
done
sha256sum "$out/images/trial.bin" "$out/images/signer.bin"

export DISCO_IMAGES=$out/images DISCO_OUT=$out
export DISCO_OFFICIAL=${DISCO_OFFICIAL:-$SIGNER/.deps/official/initial_firmware_v1.10.5.bin}
official_is() {
  echo "b46b6b3ea256bc9f9d4da4250c0d6ffdfc1800cbb44a8845810e045c5e8cae01  $1" | sha256sum --quiet -c
}
if [ ! -f "$DISCO_OFFICIAL" ]; then
  mkdir -p "$(dirname "$DISCO_OFFICIAL")"
  curl -fsSL --max-time 60 -o "$LOGS/initial_firmware_v1.10.5.bin" \
    https://github.com/cryptoadvance/specter-diy/releases/download/v1.10.5/initial_firmware_v1.10.5.bin
  official_is "$LOGS/initial_firmware_v1.10.5.bin"
  cp "$LOGS/initial_firmware_v1.10.5.bin" "$DISCO_OFFICIAL"
fi
official_is "$DISCO_OFFICIAL"
# What the journeys of the signer compare with: the command line, and the files that it signs.
export DISCO_TOOLS=$out/tools
mkdir -p "$DISCO_TOOLS/files"
(cd "$SIGNER/cli" && cargo build --quiet --release --locked --target-dir "$LOGS/cli")
cp "$LOGS/cli/release/oxivault-signer" "$DISCO_TOOLS"
(cd "$SIGNER/simulator" && cargo run --quiet --release --locked --target-dir "$LOGS/files" --example files -- "$DISCO_TOOLS/files")

# Each line: the panel, and a journey of the trial or of the signer. The longest come first, so that all end
# at about the same time. One that fails does not stop the others, but the gate.
{
if [ -n "${SHARED_JOURNEY_FILES:-}" ]; then echo "otm8009a signer shared"; fi
cat <<'LIST'
faults signer nt35510
otm8009a signer times-tap-64
otm8009a signer times-tap-20
otm8009a signer times-tap-1
faults trial
otm8009a signer texts
otm8009a signer hundred
otm8009a signer hands-on
nt35510 signer payments
nt35510 signer large-codes
otm8009a signer codes
nt35510 signer codes
otm8009a signer receiving
nt35510 signer receiving
otm8009a signer pulled
otm8009a signer power-0
nt35510 signer power-1
otm8009a signer power-2
otm8009a signer secrets
nt35510 signer dice-12
otm8009a signer dice-24
nt35510 signer dice-exits
nt35510 signer mistakes
nt35510 signer scanners
nt35510 signer scanner-stop
nt35510 signer scanner-lock
otm8009a signer scanner-stop
otm8009a signer scanner-lock
nt35510 signer quiet
nt35510 signer quiet-words
otm8009a signer words-codes
nt35510 signer words-codes
nt35510 signer typing
otm8009a signer fingers
nt35510 signer refusals
otm8009a signer message
otm8009a signer card
nt35510 signer card
otm8009a signer times-keys
otm8009a signer times-payment
otm8009a signer times-fields
otm8009a signer times-time-2-2-0
otm8009a signer times-time-20-2-0
otm8009a signer times-time-64-2-0
otm8009a signer times-time-64-64-0
otm8009a signer times-time-5-2-1000
otm8009a trial vendor
nt35510 trial vendor-scanner
otm8009a trial happy
nt35510 trial happy
otm8009a trial no-card
otm8009a trial deny
otm8009a trial pulled
otm8009a trial power-cut
otm8009a trial absent
otm8009a trial wrong-speed
otm8009a trial garbled
otm8009a trial slow
otm8009a trial overlong
otm8009a trial rng-failed
otm8009a trial silent-DB
otm8009a trial strange-DB
otm8009a trial silent-DB-DA
otm8009a trial silent-DB-DA-A1
otm8009a trial strange-DB-DA-A1
otm8009a trial touch-silent
otm8009a trial touch-other
otm8009a trial touch
otm8009a trial no-lsi
nt35510 trial silent-DA
nt35510 trial silent-DB-DA
nt35510 trial strange-DA-A1
nt35510 trial touch-cd
nt35510 trial scan-factory
nt35510 trial scan-specter
nt35510 trial scan-one-speed
LIST
} | xargs -P "${JOBS:-$(nproc)}" -L 1 sh "$SIGNER/scripts/disco-journey.sh"
