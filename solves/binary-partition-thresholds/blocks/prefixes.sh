#!/bin/sh
set -eu
export LEAN_PATH=.
for m in Base Bridge Machine Lift Stream Sharp Lift2 Stability Corollaries Prefixes Envelope Caller; do
  echo "checking $m"
  lean -s65536 -j1 -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
