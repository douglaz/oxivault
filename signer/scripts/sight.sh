#!/bin/sh
# sight.sh: how many of the drawn pictures of QR codes the Maix Cube's reader takes, and how many ZBar takes of the
# same ones. See sight/examples/pictures.rs.
set -eu
SIGNER_SHELL=disco
. "$(dirname "$0")/env.sh"
pictures=$LOGS/pictures
mkdir "$pictures"
(cd "$SIGNER/sight" && cargo run --quiet --release --locked --target-dir "$SIGNER/.work/sight" --example pictures -- "$pictures")
cd "$pictures"
echo "The same by ZBar"
# Each name is that of a row, a version and a round.
find . -name '*.pgm' -printf '%f\n' | xargs -P "${JOBS:-4}" -I{} sh -c '
  texts=$(zbarimg --quiet --raw -Sdisable -Sqrcode.enable "$1" 2>/dev/null | sort) || true
  [ "$texts" != "$(cat "${1%.pgm}.txt")" ] || echo "$1"' sh {} |
  awk -F- '{ good[$1, $2]++; if ($2 <= 27) all++ }
    END { split("1 2 4 7 10 13 17 20 23 27 30 35 40", version, " ")
          for (row = 0; row < 12; row++) {
            line = sprintf("%10s", "")
            for (i = 1; i <= 13; i++) line = line sprintf("%4d", good[row, version[i]])
            print line }
          print all " of 960 up to version 27" }'
