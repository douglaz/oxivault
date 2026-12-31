#!/bin/sh
# Populate the local Krux cache, verify the release and optionally prepare its Cube flash image.
set -eu
signer=$(cd "$(dirname "$0")/.." && pwd)
tag=v26.11.0
release=krux-$tag
cache=$signer/.deps/$release
upstream=https://github.com/selfcustody/krux/releases/download/$tag
mkdir -p "$cache"
stage=$(mktemp -d "$cache/fetch.XXXXXX")
trap 'rm -rf -- "$stage"' EXIT
fetch() {
  if [ -f "$cache/$2" ]; then
    ln -s "$cache/$2" "$stage/$2"
  else
    curl -fsSL --retry 3 -o "$stage/$2" "$1"
  fi
}
for file in "$release.zip" SHA256SUMS SHA256SUMS.sig SHA256SUMS.asc; do
  fetch "$upstream/$file" "$file"
done
fetch "https://raw.githubusercontent.com/selfcustody/krux/$tag/selfcustody.pem" selfcustody.pem
python3 "$signer/journeys/cube/boot.py" "$stage" "$@"
for file in "$release.zip" SHA256SUMS SHA256SUMS.sig SHA256SUMS.asc selfcustody.pem; do
  if [ ! -L "$stage/$file" ]; then
    mv "$stage/$file" "$cache/$file"
  fi
done
