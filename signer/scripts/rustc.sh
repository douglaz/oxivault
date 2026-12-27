#!/bin/sh
# rustc.sh RUSTC ARGS...: the compiler, for images. Cargo mixes the folder of each crate into the names of
# its functions, and the linker sorts by them. Here only the name of the crate counts, so that an image
# has the same bytes from any folder.
set -eu
before= name=
for argument; do
  [ "$before" = --crate-name ] && name=$argument
  before=$argument
done
for argument; do
  shift
  case $argument in
    metadata=*) argument=metadata=$name ;;
  esac
  set -- "$@" "$argument"
done
exec "$@"
