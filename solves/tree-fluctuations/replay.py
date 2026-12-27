"""Replay the paper's Lean modules in a fresh object directory, without downloading.

Run from the package root. Set MATHLIB_OBJECTS to a path list of directories
containing the pinned Mathlib and dependency objects. With a populated Lake
cache and LEAN_PATH supplied by Lake, omit MATHLIB_OBJECTS. Local modules
are always built into a new directory. The script writes the receipt to stdout.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SOURCE = re.compile(r"(?m)^import\s+([A-Za-z0-9_.]+)")
UNSUPPORTED = re.compile(r"\b(sorry|admit|unsafe|native_decide|axiom|implemented_by|extern|run_tac)\b")


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    files = [*ROOT.glob("*.lean"), *(ROOT / "Variation").rglob("*.lean")]
    files = [f for f in files if f.name != "lakefile.lean"]
    modules = {".".join(f.relative_to(ROOT).with_suffix("").parts): f for f in files}
    pending = {}
    for key, file in modules.items():
        source = file.read_text()
        if UNSUPPORTED.search(source):
            raise ValueError(f"{key} contains an unsupported declaration or proof device")
        pending[key] = {dep for dep in SOURCE.findall(source) if not dep.startswith("Mathlib")}
    while pending:
        batch = sorted(k for k, deps in pending.items() if not deps)
        if not batch:
            raise ValueError(f"missing dependency or cycle: {pending}")
        for k in batch:
            yield k, modules[k]
            del pending[k]
        for deps in pending.values():
            deps.difference_update(batch)


def main():
    lean = shutil.which("lean")
    checker = shutil.which("leanchecker")
    if not (lean and checker):
        raise RuntimeError("Put the lean and leanchecker binaries on PATH.")
    rev = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, text=True).strip()
    if f"version {rev}," not in version:
        raise RuntimeError(f"Wrong Lean version. Expected {rev}, received {version}")
    print(version)
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    pin = next(p["rev"] for p in lock["packages"] if p["name"] == "mathlib")
    print(f"Mathlib object cache trusted. Expected revision per manifest {pin}")
    paths = os.getenv("MATHLIB_OBJECTS") or os.getenv("LEAN_PATH", "")
    deps = [Path(p).resolve() for p in paths.split(os.pathsep) if p]
    local = (ROOT / ".lake/build/lib/lean").resolve()
    deps = [p for p in deps if p != local and p != ROOT and p.is_dir()]
    if not any((p / "Mathlib").is_dir() for p in deps):
        raise RuntimeError("No Mathlib objects found in MATHLIB_OBJECTS or LEAN_PATH.")
    for p in deps:
        if any((p / f).exists() for f in ("Examples.olean", "Variation.olean", "Variation")):
            raise RuntimeError(f"Shadowing project objects present under {p}")
    plan = list(inventory())
    initial = {k: digest(f) for k, f in plan}
    count = 0
    with tempfile.TemporaryDirectory(prefix="variation-check-") as tmp:
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join([tmp, *map(str, deps)])
        env["LEAN_NUM_THREADS"] = "3"
        env["TMPDIR"] = tmp
        for key, file in plan:
            source = file.relative_to(ROOT)
            out = Path(tmp) / source.with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            print(f"{key} {initial[key]}", flush=True)
            for args in ([lean, "-j3", "-s", "65536", "-o", out, source],
                         [checker, "-v", key]):
                result = subprocess.run(args, cwd=ROOT, env=env, text=True,
                                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                status = result.stdout
                if status.strip():
                    print(status.strip(), flush=True)
                if result.returncode or re.search(r"warning:|error:|sorryAx", status):
                    raise RuntimeError(f"{key} failed")
                if args[0] == checker and "replaying " + key not in status:
                    raise RuntimeError(f"No replay marker for {key}")
                if key == "VariationAudit" and args[0] == lean:
                    lines = re.findall(r"depends on axioms: \[([^\]]*)\]", status)
                    if len(lines) != file.read_text().count("#print axioms"):
                        raise RuntimeError("Incomplete axiom report")
                    for line in lines:
                        if not {s.strip() for s in line.split(",")} <= ALLOWED:
                            raise RuntimeError(f"Unexpected axiom in {line}")
                    count = len(lines)
    if initial != {k: digest(f) for k, f in inventory()}:
        raise RuntimeError("Sources changed during the check.")
    print(f"OK: {len(plan)} modules compiled and replayed, {count} variation axiom queries.")


if __name__ == "__main__":
    main()
