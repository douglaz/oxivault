# Shared settings, read by the other scripts. Every cache stays under SIGNER_CACHE.
SIGNER=$(cd "$(dirname "$0")/.." && pwd)
export SIGNER_CACHE="${SIGNER_CACHE:-$SIGNER/.deps/cache}"
export CARGO_HOME="$SIGNER_CACHE/cargo"
export MATHLIB_CACHE_DIR="$SIGNER_CACHE/mathlib"
export XDG_CACHE_HOME="$SIGNER_CACHE/xdg"
mkdir -p "$SIGNER_CACHE"
# The shell sets CC to the compiler for this machine, which would be taken for every target.
export CC_thumbv7em_none_eabihf=arm-none-eabi-gcc
# Nothing is written next to the scripts.
export PYTHONDONTWRITEBYTECODE=1
# Build and use Aeneas' native plugins, which its build leaves out when CI is set.
unset CI
# Lake would first look for a compiled library in a release, which no digest here covers.
export LAKE_NO_CACHE=1

# Enter the pinned shell if the caller is not in it. A script can ask for another one than the usual.
if [ "${IN_SIGNER_SHELL:-}" != "${SIGNER_SHELL:-default}" ]; then
  exec nix develop "$SIGNER#${SIGNER_SHELL:-default}" -c sh "$0" "$@"
fi

# start NAME CMD...: run a part in the background with its output in a log.
# finish: wait for the parts in PARTS, show the log of each that failed, and fail if any did.
LOGS=$(mktemp -d "${TMPDIR:-/tmp}/signer-logs.XXXXXX")
trap 'rm -r -- "$LOGS"' EXIT
PARTS=
start() {
  part=$1; shift
  PARTS="$PARTS $part"
  # The inner "set -e" stops a part at its first failing step. It would have no effect in a command
  # with "||" behind it.
  ( began=$(date +%s); set +e; ( set -e; "$@" ) >"$LOGS/$part.log" 2>&1; code=$?
    echo "$code $(( $(date +%s) - began ))" >"$LOGS/$part.exit" ) &
  echo $! >"$LOGS/$part.pid"
}
# A killed writer may leave no file, a partial line or only one field.
read_result() {
  read -r code seconds || return 1
  case "$code:$seconds" in
    :*|*:|*:*:*|*[!0-9:]*) return 1 ;;
  esac
}
finish() {
  for part in $PARTS; do
    wait "$(cat "$LOGS/$part.pid")" || :
  done
  failed=0
  for part in $PARTS; do
    if ! read_result <"$LOGS/$part.exit"; then
      echo "FAIL  $part (missing or incomplete result)"
      failed=1
    elif [ "$code" = 0 ] && [ -r "$LOGS/$part.log" ] && ! grep -q '^FAIL' "$LOGS/$part.log"; then
      echo "ok    $part (${seconds}s)"
    else
      echo "FAIL  $part (${seconds}s, exit $code)"; tail -n 60 "$LOGS/$part.log"; failed=1
    fi
  done
  PARTS=
  return $failed
}
