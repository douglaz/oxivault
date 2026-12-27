#!/bin/sh
# disco-image.sh FOLDER [WHAT...]: builds the raw images for the STM32F469I-DISCO, which go to 0x08000000.
# `signer` is the signer, and `trial` has the tests of the hardware. Without WHAT it is both.
set -eu
SIGNER_SHELL=disco
. "$(dirname "$0")/env.sh"
[ $# -gt 0 ] || { echo "usage: disco-image.sh FOLDER [WHAT...]" >&2; exit 2; }
mkdir -p "$1"
out=$(cd "$1" && pwd); shift
[ $# -gt 0 ] || set -- trial signer
target=${DISCO_TARGET:-$SIGNER/.work/disco-build}
cpu=thumbv7em-none-eabihf
export RUSTC_WRAPPER="$SIGNER/scripts/rustc.sh"
# No file of an image knows in which folder it was made.
export RUSTFLAGS="-C target-cpu=cortex-m4 -C link-arg=-T$SIGNER/disco/link.x --remap-path-prefix=$SIGNER=signer --remap-path-prefix=$CARGO_HOME=cargo"
export CFLAGS_thumbv7em_none_eabihf="-ffile-prefix-map=$SIGNER=signer -ffile-prefix-map=$CARGO_HOME=cargo"
for what; do
  case $what in
    trial) crate=disco ;;
    signer) crate=specter ;;
    *) echo "unknown image $what" >&2; exit 2 ;;
  esac
  cargo build --quiet --release --locked --target "$cpu" --target-dir "$target" --manifest-path "$SIGNER/$crate/Cargo.toml"
  cp "$target/$cpu/release/oxivault-signer-$crate" "$out/$what.elf"
  arm-none-eabi-objcopy -O binary "$out/$what.elf" "$out/$what.bin"
  arm-none-eabi-size "$out/$what.elf"
  python3 "$SIGNER/scripts/disco-image.py" "$out/$what.elf"
done
