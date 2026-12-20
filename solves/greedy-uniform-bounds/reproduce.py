from pathlib import Path
import subprocess
import sys

if sys.version_info < (3, 10) or not __debug__:
    raise RuntimeError("Use Python 3.10+ with assertions enabled")
base = Path(__file__).resolve().parent / "proof"
commands = [
    'check-fourth.py',
    'check-rows.py',
    'check-transfer.py',
    'check-strings.py',
    'check-limits.py',
    'check-small.py',
    'check-heights.py',
    'check-cutoff.py',
    'multiplicity/offsets.py',
    'multiplicity/heights.py',
    'check-seventh.py',
    'check-rooms.py',
    'check-trials.py',
]
for command in commands:
    name, *args = command.split()
    p = base / name
    print("Running", command, flush=True)
    subprocess.run([sys.executable, "-I", "-B", p.name, *args], cwd=p.parent, check=True)
print("All checks passed")
