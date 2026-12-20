"""Compile and kernel-recheck the three elementary plane reductions with Lean 4.36.0."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent / "sources/small-orders"
prefix = Path(sys.argv[1]).resolve()
version = subprocess.check_output([prefix/"bin/lean", "--version"], text=True).strip()
assert version.startswith("Lean (version 4.36.0,")
print(version, flush=True)
with TemporaryDirectory() as temporary:
    scratch = Path(temporary)
    env = {"PATH":str(prefix/"bin"), "LEAN_PATH":temporary, "HOME":temporary, "TMPDIR":temporary}
    for source in (root/"StarClearing.lean", root/"order-seven/MarkedType.lean", root/"one-sided/ErrorEndpoints.lean"):
        dest = scratch / source.name
        shutil.copyfile(source, dest)
        subprocess.run([prefix/"bin/lean","-DwarningAsError=true","-o",dest.with_suffix(".olean"),dest.name], cwd=scratch,env=env,check=True)
        subprocess.run([prefix/"bin/leanchecker","-v",dest.stem], cwd=scratch,env=env,check=True)
        print("Kernel checked:", dest.stem, flush=True)
