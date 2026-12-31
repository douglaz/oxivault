#!/bin/sh
# Full gate: the quick gate from a clean build of our own code, a second check of every proof, the
# comparison with other crates, a run with Bitcoin Core, the check for branches on secrets, the
# deliberate faults, the device builds, and the journeys of an emulated Coldcard Q and Mk4. STATES as in
# journeys.sh, with the state of the Mk4 in its folder mk4.
# full.sh device runs the device builds and journeys with their regtest setup.
# full.sh cube runs only the Maix Cube checks.
set -eu
case ${1:-} in
  disco | cube)
    group=$1
    shift
    exec sh "$(dirname "$0")/$group.sh" "$@"
    ;;
esac
. "$(dirname "$0")/env.sh"
S=$SIGNER/scripts
echo "commit $(git -C "$SIGNER" rev-parse HEAD)"
git -C "$SIGNER" status --short -- "$SIGNER"

compare() {
  (cd "$SIGNER/curve" && cargo test --quiet --locked --lib -- --nocapture)
  python3 "$S/schnorr-fault.py"
  (cd "$SIGNER/curve/hacl" && sha256sum --quiet -c SHA256SUMS)
  for crate in curve screen cli device simulator files journeys compare; do
    cd "$SIGNER/$crate"
    cargo fmt --check
    cargo clippy --quiet --all-targets --locked -- -D warnings
  done
  cargo test --quiet --locked -- --nocapture
}
# The screens, compared with the stored pictures and read back.
screens() {
  for crate in screen simulator; do
    cd "$SIGNER/$crate"
    cargo test --quiet --locked
  done
}
# Lean's own checker reads the compiled proofs again and replays them, without the tactics. One
# module at a time: given all of them at once it crashes. It takes a name for all modules below it as
# well, so no module may have the name of a folder.
recheck() {
  cd "$SIGNER/proofs"
  checker=$(command -v leanchecker)
  case $checker in /*) ;; *) echo "Lean checker does not have an absolute path" >&2; exit 1 ;; esac
  cut -d' ' -f2 OxivaultSigner.lean | xargs -P 4 -n 1 lake env "$checker"
  echo "$(wc -l <OxivaultSigner.lean) modules replayed"
}
# Damaged and hostile input: the attacks by hand, every stored input once more, and a short look for new ones.
hostile() {
  (cd "$SIGNER/hostile" && cargo clippy --quiet --all-targets --locked -- -D warnings && cargo test --quiet --locked)
  sh "$S/hostile.sh" short 20
  sh "$S/hostile.sh" faults
}
# The images of the firmware, and then the journeys, which use them.
device() {
  state_source=${STATES:-$SIGNER/.deps/states}
  sh "$S/emulator.sh" q
  q_states=$state_source
  q_result=0
  if [ ! -r "$q_states/6-pin.state" ]; then
    q_states=$SIGNER/.work/states-q
    sh "$S/factory.sh" "$q_states" || q_result=$?
  fi
  sh "$S/twice.sh"
  sh "$S/twice.sh" mk4
  if [ "$q_result" = 0 ]; then
    STATES=$q_states JOBS=${Q_JOBS:-${JOBS:-6}} sh "$S/journeys.sh" ${Q_JOURNEYS:-} || q_result=$?
  fi
  # The Mk4 journeys leave states of this build beside the unit with a PIN.
  rm -rf -- "$SIGNER/.work/states-mk4"
  mkdir -p "$SIGNER/.work/states-mk4"
  cp "$state_source/mk4/6-pin.state" "$SIGNER/.work/states-mk4/"
  JOBS=${Q_JOBS:-${JOBS:-6}} sh "$S/journeys-mk4.sh" "$SIGNER/.work/states-mk4" "$SIGNER/.work/journeys-mk4"
  [ "$q_result" = 0 ]
}

# Bitcoin Core first makes the shared wallet and its payments for the Q journeys.
export SHARED_JOURNEY_FILES="$LOGS/shared"
if [ "${1:-}" = device ]; then
  sh "$S/regtest.sh"
  device
  exit
fi

rm -rf -- "$SIGNER/proofs/.lake/build" "$SIGNER/core/target"
# Cargo makes a missing target folder under a passing name first. Another Cargo that lists the same crate at
# that moment fails, so all of these folders exist before the parts start.
for manifest in "$SIGNER"/*/Cargo.toml; do
  mkdir -p "$(dirname "$manifest")/target"
done
start regtest sh "$S/regtest.sh"
finish
# These take the longest and need nothing from the others, so only the last "finish" waits for them.
start device device
start disco sh "$S/disco.sh"
start cube sh "$S/cube.sh"
PARTS=
start quick-from-clean sh "$S/quick.sh"
start compare compare
start screens screens
start hostile hostile
start window sh "$S/window.sh"
start builds sh "$S/builds.sh"
start secrets sh "$S/secrets.sh"
result=0
finish || result=1
cat "$LOGS/quick-from-clean.log" "$LOGS/builds.log" "$LOGS/secrets.log" "$LOGS/regtest.log" \
  "$LOGS/window.log" "$LOGS/hostile.log" || result=1
grep -ohE '(official|random) [a-z0-9 ,]+: \{.*' "$LOGS/compare.log" || result=1

# Both read the proofs that were just built.
start recheck recheck
start faults env JOBS="${FAULT_JOBS:-${JOBS:-8}}" sh "$S/faults.sh"
PARTS="$PARTS device disco cube"
finish || result=1
cat "$LOGS/recheck.log" "$LOGS/faults.log" "$LOGS/device.log" "$LOGS/disco.log" "$LOGS/cube.log" || result=1
exit "$result"
