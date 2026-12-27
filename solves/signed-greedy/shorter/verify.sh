#!/bin/sh
set -eu
cd "$(dirname "$0")"
c++ -std=c++17 -Wall -O3 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all replay.cpp -o replay
if printf '5 -6 -6 2 5 6 64 1\n' | ./replay; then
  echo 'The incorrect period was accepted' >&2
  exit 1
else
  test "$?" = 1
  echo 'Incorrect period rejected as expected'
fi
python3 -B coverage.py
