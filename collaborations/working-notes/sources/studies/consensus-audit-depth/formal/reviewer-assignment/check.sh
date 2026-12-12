#!/bin/sh
set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
"${PYTHON:-python3}" "$here/export_inputs.py" --check
cd "$here"

lean --version
cache="$here/../../.cache"
mkdir -p "$cache"
build_dir=$(mktemp -d "$cache/reviewer-lean.XXXXXXXX")
trap 'rm -rf "$build_dir"' EXIT
trap 'exit 1' HUP INT TERM
export LEAN_PATH="$build_dir"

for module in Assignment Experiment ReleasedInputs Check; do
    lean -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean"
done

"$(lean --print-prefix)/bin/leanchecker" -v Assignment Experiment ReleasedInputs Check
