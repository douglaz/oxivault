#!/bin/sh
# emulator.sh: gets what the journeys need and what is not ours: wltemu and one crate of its emulator,
# both with small changes (../journeys/emulator), and the official firmware as its vendor published it.
# Needs the network. Safe to run again.
set -eu
if [ "${1:-}" = cube ]; then
  SIGNER_SHELL=disco
fi
. "$(dirname "$0")/env.sh"
if [ "${1:-}" = cube ]; then
  exec sh "$SIGNER/scripts/cube-release.sh"
fi
DEPS=$SIGNER/.deps
mkdir -p "$DEPS/official"
get() { curl -fsSL --retry 3 -o "$2" "$1"; }

if [ ! -e "$DEPS/wltemu/.ready" ]; then
  [ -d "$DEPS/wltemu/.git" ] || git init -q "$DEPS/wltemu"
  git -C "$DEPS/wltemu" fetch -q --depth 1 https://github.com/rsemu/wltemu 81e78054c0cebae8addd95ab066aec077fd0ce22
  git -C "$DEPS/wltemu" checkout -q --detach --force FETCH_HEAD
  patch -s -p1 -d "$DEPS/wltemu" <"$SIGNER/journeys/emulator/wltemu.patch"
  touch "$DEPS/wltemu/.ready"
fi
if [ ! -e "$DEPS/rsemu-dev-stm32/.ready" ]; then
  get https://static.crates.io/crates/rsemu-dev-stm32/rsemu-dev-stm32-0.3.3.crate "$DEPS/rsemu.crate"
  echo "0d28c04114ce312ac8865dc43e1b34e658df06c8466176f8a6892d5cdeb0e681  $DEPS/rsemu.crate" | sha256sum --quiet -c
  mkdir -p "$DEPS/rsemu-dev-stm32"
  tar -xzf "$DEPS/rsemu.crate" -C "$DEPS/rsemu-dev-stm32" --strip-components=1
  patch -s -p1 -d "$DEPS/rsemu-dev-stm32" <"$SIGNER/journeys/emulator/rsemu-dev-stm32.patch"
  touch "$DEPS/rsemu-dev-stm32/.ready"
fi
# The one for the soldering line, which the emulator starts from, and the one for users.
official() {
  while read -r digest name; do
    file=$DEPS/official/$name
    if [ ! -e "$file" ]; then
      get "https://media.githubusercontent.com/media/TibaneLabs/coldcard-firmware-archive/main/$1/$name" "$file.new"
      echo "$digest  $file.new" | sha256sum --quiet -c
      mv "$file.new" "$file"
    fi
    echo "$digest  $file" | sha256sum --quiet -c
  done
}
case ${1:-q} in
q) official q1 <<LIST
8ecd640fe97d373c2002b5035ae9ba07deb2f9ff50d5291d4fa1500541e4b4b9 2026-09-30T2025-v1.5.3Q-q1-coldcard-factory.dfu
66aa6a76ffe17ee53adb7a3278e095da39d32decb71f44e1b20a2ee642a1c74d 2026-09-30T2025-v1.5.3Q-q1-coldcard.dfu
LIST
;;
mk4) official mk <"$SIGNER/scripts/mk4.sha256" ;;
*) echo 'usage: emulator.sh [q|mk4|cube]' >&2; exit 2 ;;
esac
