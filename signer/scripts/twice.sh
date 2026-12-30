#!/bin/sh
# twice.sh [q|mk4]: builds the images here and in a copy of the sources in another folder, checks that both are
# the same to the last byte, and then checks the images. They are left in .work/images, with those that
# have faults for the journeys.
set -eu
. "$(dirname "$0")/env.sh"
python3 "$SIGNER/scripts/frames-test.py"
case ${1:-q} in
  q) export COLDCARD_BOARD=q; set -- signer trial; OUT=$SIGNER/.work/images
     rm -rf -- "$SIGNER/.work/firmware" ;;
  mk4) export COLDCARD_BOARD=mk4; set -- signer trial; OUT=$SIGNER/.work/images-mk4
       rm -rf -- "$SIGNER/.work/firmware-mk4" ;;
  *) echo 'usage: twice.sh [q|mk4]' >&2; exit 2 ;;
esac
OTHER=$LOGS/another/folder/for/the/signer
mkdir -p "$OTHER"
for part in card core curve files q screen updater firmware image scripts; do
  (cd "$SIGNER" && tar -c --exclude=target "$part") | tar -x -C "$OTHER"
done
start here sh "$SIGNER/scripts/images.sh" "$OUT" "$@"
start there sh "$OTHER/scripts/images.sh" "$LOGS/images" "$@"
finish
for what; do
  cmp "$OUT/$what.dfu" "$LOGS/images/$what.dfu"
done
echo "the images are the same from two folders:"
(cd "$OUT" && for what; do sha256sum "$what.dfu"; done)
python3 "$SIGNER/scripts/firmware.py" "$OUT" "$@"
sh "$SIGNER/scripts/images.sh" "$OUT" panic hang stack blank
if [ "$COLDCARD_BOARD" = q ]; then
  python3 "$SIGNER/scripts/spoiled.py" "$OTHER" "$OUT"
fi
