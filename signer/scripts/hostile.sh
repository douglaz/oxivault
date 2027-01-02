#!/bin/sh
# Damaged and hostile input, by libFuzzer. The targets with C code have the sanitizers for addresses and
# undefined behaviour. The others are safe Rust, and without the sanitizers they are many times faster.
#
# hostile.sh build [TARGET...]           the fuzzers, in hostile/target/bin
# hostile.sh short [SECONDS]             every target from its stored inputs, 60 seconds by default
# hostile.sh long TARGET [SECONDS]       one target with JOBS processors (8), an hour by default. New inputs go
#                                        to .work/hostile/TARGET, and what breaks a rule to artifacts/
# hostile.sh keep TARGET                 stores the smallest set of inputs that reaches as much
# hostile.sh coverage TARGET...          which lines the inputs of these targets reach, by file, and
#                                        each line in .work/hostile/lines.txt
# hostile.sh faults [NAME...]            whether the rules of the targets notice deliberate faults
set -eu
SIGNER_SHELL=hostile
. "$(dirname "$0")/env.sh"
H=$SIGNER/hostile
WORK=$SIGNER/.work/hostile
TRIPLE=x86_64-unknown-linux-gnu
BIN=$H/target/bin
# SANITIZED= builds all without sanitizers. That finds new inputs faster, and a build with them then checks these.
SANITIZED=${SANITIZED-curve payment shared}
targets() { echo curve payment card codes program updater shared picture; }

# A leak is no matter for a program without a heap, and looking for one takes long.
export ASAN_OPTIONS=detect_leaks=0:detect_stack_use_after_return=0

# Undefined behaviour in the C code stops the program, as a bad address does.
C_CHECKED="-g -fsanitize=address,undefined -fsanitize-trap=undefined -fsanitize=fuzzer-no-link"
# Without a look at each comparison the others are three times faster again. They make their inputs by structure,
# so there is little to guess.
build() {
  mkdir -p "$BIN"
  for target; do
    case " $SANITIZED " in
      *" $target "*) kind=address flags=$C_CHECKED compares= ;;
      *) kind=none flags= compares=--no-trace-compares ;;
    esac
    (cd "$H" && CFLAGS_x86_64_unknown_linux_gnu=$flags cargo fuzz build --sanitizer "$kind" --fuzz-dir "$H" \
      $compares --features fuzz --target-dir "$H/target/$kind" "$target")
    cp "$H/target/$kind/$TRIPLE/release/$target" "$BIN/"
  done
}

# fuzz TARGET FOLDER OPTION...
# A payment with thousands of pages takes up to 14 seconds. The limit is for one that never ends, on a machine that may be busy.
fuzz() {
  target=$1 folder=$2; shift 2
  mkdir -p "$folder" "$H/artifacts/$target" "$H/corpus/$target"
  "$BIN/$target" -artifact_prefix="$H/artifacts/$target/" -rss_limit_mb=2048 -timeout=120 -len_control=0 -max_len=600 \
    -print_final_stats=1 "$@" "$folder" "$H/corpus/$target"
}

what=${1:-}; [ $# = 0 ] || shift
case $what in
  build) [ $# -gt 0 ] || set -- $(targets); build "$@" ;;
  short)
    build $(targets)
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
    finish && code=0 || code=1
    # What the inputs reached at the start and at the end. If it is the same, the run found nothing new.
    grep -ahE '(INITED|DONE) .*cov:' "$LOGS/$1"-*.log | cut -c 1-70
    exit $code
    ;;
  keep)
    mkdir -p "$LOGS/kept"
    # Without the counters it is enough that each edge is reached, however often. The smallest set, because
    # the full gate runs each of them.
    "$BIN/$1" -set_cover_merge=1 -use_counters=0 -rss_limit_mb=4096 "$LOGS/kept" "$H/corpus/$1" "$WORK/$1"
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
    cp "$LOGS/coverage.txt" "$LOGS/lines.txt" "$WORK/"
    cat "$LOGS/coverage.txt"
    ;;
  faults) python3 "$SIGNER/scripts/hostile_faults.py" "$SIGNER" "$@" ;;
  *) sed -n '2,14s/^# \{0,1\}//p' "$0"; exit 2 ;;
esac
