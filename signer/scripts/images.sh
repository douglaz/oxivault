#!/bin/sh
# images.sh FOLDER [WHAT...]: builds the images for a Coldcard and puts them there. `signer` is the one
# for users. `trial` has the tests of the hardware and the road over USB, and no signer. The others have a
# normal part that fails, for the journeys: panic, hang, stack, blank.
# Without WHAT it makes the regular images for COLDCARD_BOARD (q by default, or mk4).
set -eu
. "$(dirname "$0")/env.sh"
OUT=$1; shift
case ${COLDCARD_BOARD:-q} in
  q) model= base= target=firmware; [ $# -gt 0 ] || set -- signer trial ;;
  mk4) model=--mk4 base=mk4 target=firmware-mk4; [ $# -gt 0 ] || set -- signer trial ;;
  *) echo 'COLDCARD_BOARD must be q or mk4' >&2; exit 2 ;;
esac
VERSION=3.0.0
DATE=20261225000000
mkdir -p "$OUT"
OUT=$(cd "$OUT" && pwd)
TARGET=$SIGNER/.work/$target
cargo build --quiet --locked --release --manifest-path "$SIGNER/image/Cargo.toml" --target-dir "$SIGNER/.work/image"
cd "$SIGNER/firmware"
# No file of the image knows in which folder it was made.
same="-C target-cpu=cortex-m4 --remap-path-prefix=$SIGNER=signer --remap-path-prefix=$CARGO_HOME=cargo"

export RUSTC_WRAPPER="$SIGNER/scripts/rustc.sh"
export CFLAGS_thumbv7em_none_eabihf="-ffile-prefix-map=$SIGNER=signer -ffile-prefix-map=$CARGO_HOME=cargo"
for what; do
  flags=$same features=$base
  case $what in
    signer) [ -z "$base" ] || { echo 'The Mk4 build is a trial image' >&2; exit 2; } ;;
    trial) features=${base:-trial} ;;
    *) flags="$same --cfg broken --cfg broken=\"$what\"" ;;
  esac
  RUSTFLAGS=$flags cargo build --quiet --locked --release --target thumbv7em-none-eabihf \
    --features "$features" --target-dir "$TARGET"
  cp "$TARGET/thumbv7em-none-eabihf/release/oxivault-signer-firmware" "$OUT/$what.elf"
  "$SIGNER/.work/image/release/oxivault-signer-image" ${model:+"$model"} make \
    "$OUT/$what.elf" "$OUT/$what.dfu" "$VERSION" "$DATE"
done
