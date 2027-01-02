#!/bin/sh
# Quick gate: format, Clippy, faults that fit, Rust tests, current translation, Lean build, axiom audit,
# and the crates of the firmware.
# quick.sh [PART...] runs only these parts: rust, translation, proofs, firmware, disco, cube, glass.
set -eu
[ $# -gt 0 ] || set -- rust translation proofs firmware disco cube glass
seen=" "
for part in "$@"; do
  case $part in
    rust | translation | proofs | firmware | disco | cube | glass) ;;
    *) echo "quick.sh has no part \"$part\"" >&2; exit 2 ;;
  esac
  case $seen in *" $part "*) echo "the part $part is named twice" >&2; exit 2 ;; esac
  seen="$seen$part "
done
. "$(dirname "$0")/env.sh"
S=$SIGNER/scripts
case $seen in
  *" proofs "*)
    if [ "$(cat "$SIGNER/.deps/aeneas-lean/.ready" 2>/dev/null || true)" != "$AENEAS_LEAN" ]; then
      echo "Run signer/scripts/setup.sh successfully before checking the proofs." >&2
      exit 1
    fi ;;
esac

rust() {
  cd "$SIGNER/core"
  cargo fmt --check
  cargo clippy --quiet --all-targets --locked -- -D warnings
  sh "$S/faults.sh" --fit
  cargo test --quiet --locked --lib
  # Only an unstable switch makes rustdoc check which error each refused program gives.
  RUSTC_BOOTSTRAP=1 cargo test --quiet --locked --doc --target-dir "$SIGNER/.work/doc"
}
translation() {
  sh "$S/translate.sh" "$SIGNER/core" "$LOGS/Generated"
  diff -ru "$SIGNER/proofs/OxivaultSigner/Generated" "$LOGS/Generated"
}
proofs() {
  python3 "$S/proof-source.py" --test
  (cd "$SIGNER/proofs" && lake build)
  sh "$S/audit.sh"
}

# What runs on a Coldcard Q around the core: the hardware, the updater, the firmware, and the image tool.
firmware() {
  for crate in files card q updater firmware image curve screen cli device simulator compare hostile; do
    (cd "$SIGNER/$crate" && cargo fmt --check)
  done
  rustfmt --check --edition 2021 "$SIGNER/journeys/src/main.rs"
  # Cargo wants the emulator for the rest, which is not everywhere.
  if [ -e "$SIGNER/.deps/wltemu/.ready" ]; then
    (cd "$SIGNER/journeys" && cargo clippy --quiet --all-targets --locked -- -D warnings)
  fi
  (cd "$SIGNER/image" && cargo clippy --quiet --all-targets --locked -- -D warnings)
  (cd "$SIGNER/image" && cargo test --quiet --locked --bin oxivault-signer-image)
  (cd "$SIGNER/hostile" && cargo clippy --quiet --all-targets --locked -- -D warnings)
  cd "$SIGNER/curve"
  cargo test --quiet --locked --lib
  cd "$SIGNER/files"
  cargo clippy --quiet --all-targets --locked -- -D warnings
  cargo test --quiet --locked
  cd "$SIGNER/updater"
  cargo clippy --quiet --all-targets --locked --features usb -- -D warnings
  cargo test --quiet --locked --features usb --test flow
  cd "$SIGNER/firmware"
  export RUSTFLAGS="-C target-cpu=cortex-m4"
  (cd "$SIGNER/q" && cargo check --quiet --locked --release --target thumbv7em-none-eabihf \
    --features mk4,usb)
  for features in "" trial mk4 mk4,trial; do
    cargo clippy --quiet --locked --release --target thumbv7em-none-eabihf --features "$features" -- -D warnings
  done
  # The whole signer as builds.sh measures it.
  cd "$SIGNER/device"
  cargo clippy --quiet --locked --release --lib --features whole --target thumbv7em-none-eabihf -- -D warnings
}

# The trial and the signer of the STM32F469I-DISCO.
disco() {
  export RUSTFLAGS="-C target-cpu=cortex-m4"
  for crate in disco specter; do
    cd "$SIGNER/$crate"
    cargo fmt --check
    cargo clippy --quiet --locked --release --target thumbv7em-none-eabihf -- -D warnings
  done
}

# The trial and the signer of the Maix Cube.
cube() {
  cd "$SIGNER/sight"
  cargo fmt --check
  cargo clippy --quiet --all-targets --locked --target-dir "$SIGNER/.work/sight" -- -D warnings
  cargo run --quiet --release --locked --target-dir "$SIGNER/.work/sight" --example pictures
  for crate in cube maix; do
    cd "$SIGNER/$crate"
    cargo fmt --check
    cargo clippy --quiet --locked --release --target riscv64gc-unknown-none-elf -- -D warnings
  done
  cd "$SIGNER/cube"
  cargo clippy --quiet --locked --release --lib --features signer --target riscv64gc-unknown-none-elf -- -D warnings
  CUBE_TARGET="$LOGS/cube-target" sh "$S/cube-image.sh" "$LOGS/cube"
}

# The shared screens, and the pages for a touch screen and for three buttons.
glass() {
  python3 "$S/font.py" --check-oled
  python3 "$S/oled-text.py"
  (cd "$SIGNER/simulator" && cargo test --quiet --locked --test mk4)
  # The pages of the Maix Cube, and its three buttons, on the simulator.
  (cd "$SIGNER/simulator" && cargo build --quiet --release --locked --bins --example files --target-dir "$SIGNER/.work/simulator")
  mkdir -p "$LOGS/tools/files"
  "$SIGNER/.work/simulator/release/examples/files" "$LOGS/tools/files"
  (cd "$SIGNER/cli" && cargo build --quiet --release --locked --target-dir "$SIGNER/.work/cli")
  cp "$SIGNER/.work/cli/release/oxivault-signer" "$LOGS/tools"
  python3 "$SIGNER/journeys/cube/signing.py" "$SIGNER/.work/simulator/release/oxivault-signer-simulator" \
    "$LOGS/tools" "$LOGS/cube-journeys" new-words typing files accounts codes buttons words-codes
  cd "$SIGNER/screen"
  cargo test --quiet --locked
  cd "$SIGNER/touch"
  cargo fmt --check
  cargo clippy --quiet --all-targets --locked -- -D warnings
  cargo test --quiet --locked --lib
  cd "$SIGNER/buttons"
  cargo fmt --check
  cargo clippy --quiet --all-targets --locked -- -D warnings
}

for part in "$@"; do
  start "$part" "$part"
done
finish
