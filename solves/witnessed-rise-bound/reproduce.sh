#!/bin/sh
# From the source directory, with the pinned toolchain and Mathlib on LEAN_PATH.
# All binaries are generated here from the accompanying Lean sources.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH to the paths of the built Mathlib and its dependencies}"
export LEAN_PATH=".:${LEAN_PATH}"
case "$(uname -s)" in
    Darwin) ext=dylib ;;
    Linux) ext=so ;;
    *) echo "Use the direct Lean commands in README.md on this platform." >&2; exit 2 ;;
esac
build_theorem() {
    lean -DautoImplicit=false -o "$1.olean" "$1.lean"
}
lean -DautoImplicit=false -o Reverse.olean -c Reverse.c Reverse.lean
leanc -O3 -DLEAN_EXPORTING -shared -o "libReverseCheck.$ext" Reverse.c
plugin="$PWD/libReverseCheck.$ext=initialize_Reverse"
for mod in Chord Unique Credit Trace Sound Controls; do build_theorem "$mod"; done
lean -DautoImplicit=false --plugin="$plugin" -o Sweep.olean Sweep.lean
build_theorem FiveFourths
lean -j6 -DautoImplicit=false --plugin="$plugin" -o SixFifthsCheck.olean SixFifthsCheck.lean
build_theorem SixFifths
build_theorem Audit
leanchecker -v Reverse Chord Unique Credit Trace Sound Controls Sweep FiveFourths SixFifthsCheck SixFifths Audit
