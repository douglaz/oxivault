#!/bin/sh
# window.sh: QR codes against other programs, and the simulator's window and Sparrow on a display that
# nobody sees. See codes.py, window.py and sparrow.py. The pictures of Sparrow stay in .work/sparrow.
set -eu
SIGNER_SHELL=window
. "$(dirname "$0")/env.sh"
S=$SIGNER/scripts
cd "$SIGNER/simulator"
cargo build --quiet --release --locked --bins --example codes --target-dir "$SIGNER/.work/simulator"
PROGRAMS=$SIGNER/.work/simulator/release
SIMULATOR=$PROGRAMS/oxivault-signer-simulator

# In a network of its own without a way out, and with a folder of its own for the sockets of displays.
# Only programs of this run can be reached, and no display of the machine.
alone() {
  mkdir -p -m 1777 /tmp/.X11-unix
  unshare --user --map-root-user --mount --net sh -c \
    'ip link set lo up && mount -t tmpfs none /tmp/.X11-unix && exec "$@"' sh "$@"
}

start codes python3 "$S/codes.py" "$PROGRAMS/examples/codes" "$SIMULATOR"
start simulator alone python3 "$S/window.py" "$SIMULATOR"
start receiving python3 "$S/receiving_faults.py"
start sparrow alone python3 "$S/sparrow.py" "$SIMULATOR" "$SIGNER/.work/sparrow"
start sparrow-shared alone python3 "$S/sparrow.py" "$SIMULATOR" "$SIGNER/.work/sparrow" shared
finish
grep -hv -e '^NOTE:' -e '^Openbox' -e '^Obt-' -e '^$' "$LOGS/codes.log" "$LOGS/simulator.log" "$LOGS/receiving.log" "$LOGS/sparrow.log" "$LOGS/sparrow-shared.log"
