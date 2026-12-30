#!/bin/sh
# twice.sh: builds the images here and in a copy of the sources in another folder, checks that both are
# the same to the last byte, and then checks the images. They are left in .work/images, with those that
# have faults for the journeys.
set -eu
. "$(dirname "$0")/env.sh"
python3 "$SIGNER/scripts/frames-test.py"
OUT=$SIGNER/.work/images
OTHER=$LOGS/another/folder/for/the/signer
rm -rf -- "$SIGNER/.work/firmware"
mkdir -p "$OTHER"
for part in card core curve files q screen updater firmware image scripts; do
  (cd "$SIGNER" && tar -c --exclude=target "$part") | tar -x -C "$OTHER"
done
start here sh "$SIGNER/scripts/images.sh" "$OUT" signer trial
start there sh "$OTHER/scripts/images.sh" "$LOGS/images" signer trial
finish
for what in signer trial; do
  cmp "$OUT/$what.dfu" "$LOGS/images/$what.dfu"
done
echo "both images are the same from two folders:"
(cd "$OUT" && sha256sum signer.dfu trial.dfu)
python3 "$SIGNER/scripts/firmware.py" "$OUT"
sh "$SIGNER/scripts/images.sh" "$OUT" panic hang stack blank
python3 "$SIGNER/scripts/spoiled.py" "$OTHER" "$OUT"
