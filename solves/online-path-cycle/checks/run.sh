#!/bin/bash
# Regenerate only in a disposable directory. Never replace the input table.
set -eu
cd "$(dirname "$0")"
python3 -B -c 'import sys; assert sys.version_info >= (3,10) and __debug__'
for check in opening paper_checks example inventory witnesses stress independent challenge compare source_match verify; do
  echo "$check.py"
  python3 -B "$check.py"
done
python3 -B - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copytree
import subprocess
import sys

with TemporaryDirectory() as tmp:
    dest = Path(tmp)
    (dest / 'proof').mkdir()
    copytree('.', dest / 'checks', ignore=lambda _, files: [f for f in files if not f.endswith('.py')])
    subprocess.run([sys.executable, '-B', 'generate.py'], cwd=dest / 'checks', check=True)
    if (dest / 'proof/Tables.lean').read_bytes() != Path('../proof/Tables.lean').read_bytes():
        raise SystemExit("Generated proof table mismatch")
print("Reconstructed Tables.lean byte for byte.")
PY
