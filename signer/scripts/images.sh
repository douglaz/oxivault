#!/bin/sh
# images.sh FOLDER [WHAT...]: builds the images for a Coldcard Q and puts them there. `signer` is the one
# for users. `trial` has the tests of the hardware and the road over USB, and no signer. The others have a
# normal part that fails, for the journeys: panic, hang, stack, blank.
# Without WHAT it is signer and trial.
set -eu
. "$(dirname "$0")/env.sh"
OUT=$1; shift
[ $# -gt 0 ] || set -- signer trial
VERSION=3.0.0
DATE=20261225000000
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
TARGET=$SIGNER/.work/firmware
cargo build --quiet --locked --release --manifest-path "$SIGNER/image/Cargo.toml" --target-dir "$SIGNER/.work/image"
cd "$SIGNER/firmware"
# No file of the image knows in which folder it was made.
same="-C target-cpu=cortex-m4 --remap-path-prefix=$SIGNER=signer --remap-path-prefix=$CARGO_HOME=cargo"

export RUSTC_WRAPPER="$SIGNER/scripts/rustc.sh"
export CFLAGS_thumbv7em_none_eabihf="-ffile-prefix-map=$SIGNER=signer -ffile-prefix-map=$CARGO_HOME=cargo"
for what; do
  flags=$same features=
  case $what in
    signer) ;;
    trial) features=trial ;;
    *) flags="$same --cfg broken --cfg broken=\"$what\"" ;;
  esac
  RUSTFLAGS=$flags cargo build --quiet --locked --release --target thumbv7em-none-eabihf \
    --features "$features" --target-dir "$TARGET"
  cp "$TARGET/thumbv7em-none-eabihf/release/oxivault-signer-firmware" "$OUT/$what.elf"
  "$SIGNER/.work/image/release/oxivault-signer-image" make "$OUT/$what.elf" "$OUT/$what.dfu" "$VERSION" "$DATE"
done
