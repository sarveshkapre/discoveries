from pathlib import Path
import subprocess
import sys

if sys.version_info < (3, 10) or not __debug__:
    raise RuntimeError("Use Python 3.10+ with assertions enabled")
base = Path(__file__).resolve().parent / "proof"
commands = [
    'seventh/formula.py 91 92 245 246',
    'eighth/data8.py 94 95 4123 4124',
    'seventh/consequences.py',
    'eighth/contacts.py',
    'eighth/consequences.py',
    'eighth/regression.py',
    'seventh/replay.py',
    'eighth/replay.py',
]
for command in commands:
    name, *args = command.split()
    p = base / name
    print("Running", command, flush=True)
    subprocess.run([sys.executable, "-I", "-B", p.name, *args], cwd=p.parent, check=True)
print("All checks passed")
