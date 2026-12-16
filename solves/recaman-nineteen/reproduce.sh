#!/bin/sh
# Use an isolated build directory with the pinned Lean and compiled Mathlib.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH for the pinned Mathlib and its dependencies}"
export LEAN_PATH=".:$LEAN_PATH"
case "$(uname -s)" in
  Darwin) ext=dylib ;;
  Linux) ext=so ;;
  *) echo "Use the manual Lean instructions." >&2; exit 2 ;;
esac
lean --version
for m in Reverse Clock Joint PlayTree Guide; do
  lean -s 65536 -j 2 -DautoImplicit=false -o "$m.olean" -c "$m.c" "$m.lean"
done
leanc -O3 -DLEAN_EXPORTING -shared -o "libGuide.$ext" Reverse.c Clock.c Joint.c PlayTree.c Guide.c
for m in Chord Unique Credit Trace Sound Rank Ordering SoundJoint PlayProof GuideProof BoundedRecord Sequence Windows; do
  lean -s 65536 -j 2 -DautoImplicit=false -o "$m.olean" "$m.lean"
done
lean -s 65536 -j 2 --plugin="$PWD/libGuide.$ext=initialize_Guide" -DautoImplicit=false -o CheckNine.olean ./CheckNine.lean
for m in Nineteen Effective Asymptotic Subtractions Triple; do
  lean -s 65536 -j 2 -DautoImplicit=false -o "$m.olean" "$m.lean"
done
lean -DautoImplicit=false Audit.lean > fresh-axioms.txt
leanchecker -v Reverse Clock Joint PlayTree Guide Chord Unique Credit Trace Sound Rank Ordering SoundJoint PlayProof GuideProof BoundedRecord CheckNine Nineteen Sequence Windows Effective Asymptotic Subtractions Triple > fresh-replay.txt 2>&1

python3 -IB audit.py fresh-axioms.txt fresh-replay.txt
c++ -std=c++17 -Wall -Wextra -O3 guide.cpp -o guide
./guide > regenerated.txt
cmp guide.txt regenerated.txt
python3 -IB direct.py
