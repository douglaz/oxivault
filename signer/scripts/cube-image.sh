#!/bin/sh
# cube-image.sh FOLDER builds the plain Maix Cube trial payload.
set -eu
SIGNER_SHELL=${IN_SIGNER_SHELL:-default}
. "$(dirname "$0")/env.sh"
[ "$#" = 1 ] || { echo "usage: cube-image.sh FOLDER" >&2; exit 2; }
mkdir -p "$1"
out=$(cd "$1" && pwd)
target=riscv64gc-unknown-none-elf
build=${CUBE_TARGET:-$SIGNER/.work/cube-build}
host=$(rustc -vV | awk '$1 == "host:" { print $2 }')
llvm="$(rustc --print sysroot)/lib/rustlib/$host/bin"
export RUSTC_WRAPPER="$SIGNER/scripts/rustc.sh" RUSTC_BOOTSTRAP=1
export RUSTFLAGS="-Zemit-stack-sizes -C link-arg=-T$SIGNER/cube/link.x --remap-path-prefix=$SIGNER=signer --remap-path-prefix=$CARGO_HOME=cargo"
cargo build --quiet --release --locked --target "$target" --target-dir "$build" --manifest-path "$SIGNER/cube/Cargo.toml"
cp "$build/$target/release/oxivault-signer-cube" "$out/trial.elf"
"$llvm/llvm-objcopy" -O binary "$out/trial.elf" "$out/trial.bin"
"$llvm/llvm-size" "$out/trial.elf"
python3 "$SIGNER/scripts/cube-image.py" "$out/trial.elf" "$llvm"
