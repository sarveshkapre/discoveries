#!/bin/sh
set -eu
export LEAN_PATH=.
for f in Base Fixed Bridge Machine Forms Cert Sound Classification; do
  lean -j1 -s65536 -o "$f.olean" "$f.lean"
  leanchecker -v "$f"
done
sh build-new.sh "$@"
