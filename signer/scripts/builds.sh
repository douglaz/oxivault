#!/bin/sh
# builds.sh: compiles the unchanged core in release mode for every device family, and measures it, with
# the calls that firmware makes (../device) and without a curve library. Then the whole signer for
# Cortex-M4, with the curve library, the screens and the QR codes. Nothing is run on a device.
set -eu
. "$(dirname "$0")/env.sh"
OUT=$SIGNER/.work/builds
rm -rf -- "$SIGNER/.work/builds"
mkdir -p "$OUT"
cd "$SIGNER/device"

# The switch makes the compiler record how much stack each function uses. The code is the same.
export RUSTFLAGS="-Zemit-stack-sizes" RUSTC_BOOTSTRAP=1

build() { cargo build --quiet --locked --release --lib --target "$1" --target-dir "$OUT/$1"; }
# Espressif's compiler has no prebuilt core library, so that is built as well.
xtensa() {
  nix develop "$SIGNER#xtensa" -c cargo build --quiet --locked --release --lib \
    -Zbuild-std=core --target "$1" --target-dir "$OUT/$1"
}

for target in x86_64-unknown-linux-gnu arm-unknown-linux-gnueabihf \
  riscv64gc-unknown-none-elf thumbv7em-none-eabihf; do
  start "$target" build "$target"
done
# Linked, so that only what is used counts.
program() {
  unset RUSTFLAGS
  cargo rustc --quiet --locked --release --lib --crate-type staticlib --features whole \
    --target thumbv7em-none-eabihf --target-dir "$SIGNER/.work/program"
  arm-none-eabi-gcc -mcpu=cortex-m4 -mthumb -mfloat-abi=hard -mfpu=fpv4-sp-d16 -nostartfiles \
    -Wl,--gc-sections,-z,noexecstack,-e,device_run,-u,DEVICE_MEMORY \
    "$(find "$SIGNER/.work/program" -name 'liboxivault_signer_device*.a' | head -n 1)" \
    -o "$SIGNER/.work/program/signer.elf"
}
rm -rf -- "$SIGNER/.work/program"
start program program
start xtensa-esp32s3-none-elf xtensa xtensa-esp32s3-none-elf
finish
python3 "$SIGNER/scripts/sizes.py" "$OUT"/*/
python3 "$SIGNER/scripts/m4.py" "$SIGNER/.work/program/signer.elf"
