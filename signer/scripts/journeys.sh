#!/bin/sh
# journeys.sh [all | JOURNEY...]: takes the images in .work/images there and back on an emulated Coldcard
# Q, with the official firmware and its boot program. Pictures and logs are left in .work/journeys.
#
# Without a name it is one journey of each kind and some of the faults, for the full gate. `all` has all
# of them and can take several hours.
# Needs emulator.sh, twice.sh, and a unit with a PIN, which factory.sh makes in .deps/states or where
# STATES says. JOBS says how many run at once. `shared` uses SHARED_JOURNEY_FILES from regtest.sh.
set -eu
. "$(dirname "$0")/env.sh"
export STATES="${STATES:-$SIGNER/.deps/states}"
WORK=$SIGNER/.work/journeys
IMAGES=$SIGNER/.work/images
OFFICIAL=$SIGNER/.deps/official
cd "$SIGNER/journeys"
cargo build --quiet --locked --release --target-dir "$SIGNER/.work/journeys-build"
go=$SIGNER/.work/journeys-build/release/journeys

# The way back, and what the updater does. These need only the first journey.
faults="spoiled-watchdog spoiled-bytes spoiled-address"
back="$faults usb usb-queue pin-cancel pin-wrong pin-refused pin-usb broken-stack refused cut-10 wrong-0 back cut-1 off deep"
# The signer. These need the unit with an open wallet, which the journey `signer` leaves.
signer="times-64 times-20 times-1 dice-12 dice-24 dice-exits words-exits words-code scenes-words-code scenes-account+taproot-account scenes-message+message-qr+journey+codes+refusals+no-previous+other-wallet+too-large+cancelled payments secrets
  pulled dark scanner scanner-memory scanner-quiet slow noise receiving many-20 way-typing-cancel way-signing-crash way-writing-hang"
# Images with a fault in what the signer does, each in a unit of its own.
broken="fault-page fault-twice fault-over fault-outer fault-dark fault-busy fault-unread fault-order fault-scanner-quiet fault-slow
  fault-garbled fault-speed fault-silent fault-noise fault-power fault-stack"
case "$*" in
  "")
    if [ -n "${SHARED_JOURNEY_FILES:-}" ]; then signer="shared $signer"; fi ;;
  all)
    back="$back wrong-board spoiled-pause spoiled-mark again fresh broken-panic broken-hang broken-blank hands-on"
    for i in $(seq 1 5); do back="$back wrong-$i"; done
    for i in $(seq 0 $(("$("$go" cuts)" - 1))); do
      case $i in 1 | 10) ;; *) back="$back cut-$i" ;; esac
    done
    # The longest one first, so that it does not run alone at the end.
    if [ -n "${SHARED_JOURNEY_FILES:-}" ]; then signer="shared $signer"; fi
    signer="many-200 $signer scenes-words+wrong-words+passphrase+outputs+no-payment+files+no-file+start
      scenes-wrong-codes+bad-scanner scenes-locked times
      way-reviewing-cancel way-signing-cancel way-scanning-cancel way-typing-crash way-reviewing-crash
      way-writing-crash way-scanning-crash way-typing-hang way-signing-hang" ;;
  *)
    back= signer= broken=
    for name; do
      case $name in
        scenes-* | payments | shared | secrets | receiving | pulled | dark | scanner | scanner-* | slow | noise | many-* | way-* | times | times-* | dice-* | words-exits | words-code) signer="$signer $name" ;;
        *) back="$back $name" ;;
      esac
    done ;;
esac
rm -rf -- "$SIGNER/.work/journeys"
mkdir -p "$WORK/states"
cp "$STATES/6-pin.state" "$WORK/states/"

cat >"$WORK/one.sh" <<ONE
began=\$(date +%s)
start="$go go $OFFICIAL/2026-09-30T2025-v1.5.3Q-q1-coldcard-factory.dfu \\
  $OFFICIAL/2026-09-30T2025-v1.5.3Q-q1-coldcard.dfu $IMAGES $WORK/states $WORK/\$1"
case \$1 in
  payments) sh "$SIGNER/scripts/payments.sh" "$WORK/payments-chain" \$start ;;
  *) \$start "\$1" ;;
esac >"$WORK/\$1.log" 2>&1 && code=0 || code=\$?
echo "\$1: exit \$code after \$((\$(date +%s) - began)) s"
[ \$code = 0 ] || { tail -n 30 "$WORK/\$1.log"; exit 1; }
ONE
several() {
  jobs=$1; shift
  [ $# = 0 ] || printf '%s\n' "$@" | xargs -P "$jobs" -n 1 sh "$WORK/one.sh"
}
JOBS=${JOBS:-6}
sh "$WORK/one.sh" there
# While one job makes the open wallet, the others do what does not need it.
if [ -n "$signer" ]; then
  if [ "$JOBS" -eq 1 ]; then
    several 1 signer $back $broken
  else
    sh "$WORK/one.sh" signer &
    first=$!
    several $((JOBS - 1)) $back $broken
    wait "$first"
  fi
  several "$JOBS" $signer
else
  several "$JOBS" $back
fi
echo "all $(ls "$WORK"/*.log | wc -l) journeys passed"
