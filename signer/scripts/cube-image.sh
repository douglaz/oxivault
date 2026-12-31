#!/bin/sh
# cube-image.sh FOLDER [WHAT...]: builds the plain payloads for the Maix Cube, which its loader puts to
# 0x80000000. `signer` is the signer, and `trial` has the tests of the hardware. Without WHAT it is both.
set -eu
SIGNER_SHELL=${IN_SIGNER_SHELL:-default}
. "$(dirname "$0")/env.sh"
[ $# -gt 0 ] || { echo "usage: cube-image.sh FOLDER [WHAT...]" >&2; exit 2; }
mkdir -p "$1"
out=$(cd "$1" && pwd); shift
[ $# -gt 0 ] || set -- trial signer
target=riscv64gc-unknown-none-elf
build=${CUBE_TARGET:-$SIGNER/.work/cube-build}
host=$(rustc -vV | awk '$1 == "host:" { print $2 }')
llvm="$(rustc --print sysroot)/lib/rustlib/$host/bin"
export RUSTC_WRAPPER="$SIGNER/scripts/rustc.sh" RUSTC_BOOTSTRAP=1
# No file of an image knows in which folder it was made.
rust="-Zemit-stack-sizes -C link-arg=-T$SIGNER/cube/link.x --remap-path-prefix=$SIGNER=signer --remap-path-prefix=$CARGO_HOME=cargo"
export AR_riscv64gc_unknown_none_elf="$llvm/llvm-ar"
export CFLAGS_riscv64gc_unknown_none_elf="$CFLAGS_riscv64gc_unknown_none_elf -fstack-size-section -ffile-prefix-map=$SIGNER=signer -ffile-prefix-map=$CARGO_HOME=cargo"
for what; do
  case $what in
    trial) crate=cube flags=$rust ;;
    # With pointers of 64 bits, one frame of the shared wallets would be larger than 4 KB if the compiler put
    # as much into it as usual. The check of the frames below says whether this is still enough.
    signer) crate=maix flags="$rust -C llvm-args=--inline-threshold=25" ;;
    *) echo "unknown image $what" >&2; exit 2 ;;
  esac
  RUSTFLAGS=$flags cargo build --quiet --release --locked --target "$target" --target-dir "$build" --manifest-path "$SIGNER/$crate/Cargo.toml"
  cp "$build/$target/release/oxivault-signer-$crate" "$out/$what.elf"
  "$llvm/llvm-objcopy" -O binary "$out/$what.elf" "$out/$what.bin"
  "$llvm/llvm-size" "$out/$what.elf"
  python3 "$SIGNER/scripts/cube-image.py" "$out/$what.elf" "$llvm"
done
