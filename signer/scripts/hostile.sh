#!/bin/sh
# Damaged and hostile input, by libFuzzer, with the sanitizers for addresses and undefined behaviour.
#
# hostile.sh build                       the fuzzers, in hostile/target
# hostile.sh short [SECONDS]             every target from its stored inputs, 60 seconds by default
# hostile.sh long TARGET [SECONDS]       one target with JOBS processors (8), an hour by default. New inputs go
#                                        to .work/hostile/TARGET, and what breaks a rule to artifacts/
# hostile.sh keep TARGET                 stores the smallest set of inputs that reaches as much
# hostile.sh coverage TARGET...          which lines the inputs of these targets reach, by file
set -eu
SIGNER_SHELL=hostile
. "$(dirname "$0")/env.sh"
H=$SIGNER/hostile
WORK=$SIGNER/.work/hostile
TRIPLE=x86_64-unknown-linux-gnu
export CARGO_TARGET_DIR="$H/target"
BIN=$H/target/$TRIPLE/release
targets() { for file in "$H"/fuzz_targets/*.rs; do basename "$file" .rs; done; }

# Undefined behaviour in the C code stops the program, as a bad address does.
export CFLAGS_x86_64_unknown_linux_gnu="-g -fsanitize=address,undefined -fsanitize-trap=undefined -fsanitize=fuzzer-no-link"
# A leak is no matter for a program without a heap, and looking for one takes long.
export ASAN_OPTIONS=detect_leaks=0:detect_stack_use_after_return=0

build() { (cd "$H" && cargo fuzz build --fuzz-dir "$H" --features fuzz); }

# fuzz TARGET FOLDER OPTION...
fuzz() {
  target=$1 folder=$2; shift 2
  mkdir -p "$folder" "$H/artifacts/$target" "$H/corpus/$target"
  "$BIN/$target" -artifact_prefix="$H/artifacts/$target/" -rss_limit_mb=2048 -timeout=25 -len_control=0 -max_len=600 \
    -print_final_stats=1 "$@" "$folder" "$H/corpus/$target"
}

what=${1:-}; [ $# = 0 ] || shift
case $what in
  build) build ;;
  short)
    build
    PARTS=
    for target in $(targets); do
      start "$target" fuzz "$target" "$LOGS/new-$target" -max_total_time="${1:-60}"
    done
    finish
    for target in $(targets); do
      echo "$target: $(grep -E 'Done|cov:' "$LOGS/$target.log" | tail -n 2 | tr '\n' ' ')"
    done
    ;;
  long)
    # A copy, so that the next build does not change what runs.
    mkdir -p "$WORK/bin"
    cp "$BIN/$1" "$WORK/bin/$1"; BIN=$WORK/bin
    # They share the folder of the inputs, and each reads there what the others find. One that breaks a rule
    # ends, and the others go on.
    PARTS=
    for job in $(seq "${JOBS:-8}"); do
      start "$1-$job" fuzz "$1" "$WORK/$1" -max_total_time="${2:-3600}" -reload=20
    done
    finish
    ;;
  keep)
    mkdir -p "$LOGS/kept"
    "$BIN/$1" -merge=1 -rss_limit_mb=2048 "$LOGS/kept" "$H/corpus/$1" "$WORK/$1"
    cp -n "$LOGS/kept"/* "$H/corpus/$1/"
    ;;
  coverage)
    # The same inputs once more through programs that count, without the sanitizers.
    [ $# -gt 0 ] || set -- $(targets)
    export CARGO_TARGET_DIR="$SIGNER/.work/hostile/counted" RUSTFLAGS="-C instrument-coverage"
    export CFLAGS_x86_64_unknown_linux_gnu="-g -fprofile-instr-generate -fcoverage-mapping"
    # Programs that run during the build count nothing.
    export LLVM_PROFILE_FILE=/dev/null
    (cd "$H" && cargo build --quiet --release --target "$TRIPLE" --example replay)
    replay=$CARGO_TARGET_DIR/$TRIPLE/release/examples/replay
    PARTS=
    for target; do
      mkdir -p "$WORK/$target" "$H/corpus/$target"
      start "$target" env LLVM_PROFILE_FILE="$LOGS/$target.profraw" "$replay" "$target" "$H/corpus/$target" "$WORK/$target"
    done
    finish
    llvm-profdata merge -sparse "$LOGS"/*.profraw -o "$LOGS/all.profdata"
    llvm-cov report "$replay" -instr-profile="$LOGS/all.profdata" \
      --ignore-filename-regex='/(\.cargo|\.deps/cache|rustc|hostile)/|/nix/store' >"$LOGS/coverage.txt"
    llvm-cov show "$replay" -instr-profile="$LOGS/all.profdata" \
      --ignore-filename-regex='/(\.cargo|\.deps/cache|rustc|hostile)/|/nix/store' >"$LOGS/lines.txt"
    cat "$LOGS/coverage.txt"
    ;;
  *) sed -n '2,11s/^# \{0,1\}//p' "$0"; exit 2 ;;
esac
