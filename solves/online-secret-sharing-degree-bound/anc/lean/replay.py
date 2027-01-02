"""Build from source, check axiom reports and replay only this project offline.

Run with Python 3.10+, pinned lean/leanchecker on PATH and local TMPDIR.
Use M for a clean, prebuilt mathlib checkout or MATHLIB_ROOT for a
manifest plus compiled package roots. See the accompanying README for the trust boundary.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
TOOLS = ("OnlineSharing", "Examples", "Audit")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, note):
    if not ok:
        raise SystemExit(note)


def run(*command):
    done = subprocess.run(command, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    check(done.returncode == 0, f"{command[0]} failed\n{done.stdout}")
    return done.stdout.strip()


def sources():
    paths = list(ROOT.glob("*.lean")) + list((ROOT / "Sharing").rglob("*.lean"))
    files = {}
    for path in sorted(paths):
        rel = path.relative_to(ROOT)
        check(not path.is_symlink(), f"Unexpected symlink at {rel}")
        name = ".".join(rel.with_suffix("").parts)
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*(\.[A-Za-z][A-Za-z0-9]*)*", name),
              f"Unexpected name {name}")
        files[name] = rel
    return files


def order(files):
    """All library sources must be reachable from the public import."""
    listed, active = [], set()

    def visit(m):
        if m in listed:
            return
        check(m in files and m not in active, f"Missing module or import cycle at {m}")
        active.add(m)
        source = files[m].read_text(encoding="utf-8")
        check(not re.search(r"(?m)^\s*(?:axiom|unsafe|opaque|set_option)\b|"
                            r"\b(?:sorry|admit|native_decide|sorryAx)\b", source),
              f"Review proof shortcuts or options in {m}")
        for n in re.findall(r"^import (\S+)", source, re.M):
            if n != "Mathlib" and not n.startswith("Mathlib."):
                visit(n)
        active.remove(m)
        listed.append(m)

    visit(TOOLS[0])
    check(set(listed) == set(files) - set(TOOLS[1:]),
          f"Check entry point and imports: {set(files)-set(listed)}")
    for m in TOOLS[1:]:
        visit(m)
    return listed


def digest(files):
    hasher = hashlib.sha256()
    for path in sorted(files.values()):
        hasher.update(path.as_posix().encode() + b"\0" + path.read_bytes() + b"\0")
    return hasher.hexdigest()


def audit(out, source):
    names = re.findall(r"^#print axioms (\S+)", source.read_text(), re.M)
    lines = out.splitlines()
    check(len(names) == len(set(names)) == len(lines) and len(names) >= 40,
          f"Unexpected audit size\n{out}")
    for line, name in zip(lines, names):
        prefix = f"'{name}' depends on axioms: ["
        check(line.startswith(prefix) and line.endswith("]"), f"Unexpected audit line {line}")
        check(set(line[len(prefix):-1].split(", ")) <= ALLOWED, line)
        print(line, flush=True)
    print(f"Axiom reports checked: {len(names)}", flush=True)


def libraries(rev):
    """Check pins before importing precompiled external libraries."""
    if os.environ.get("MATHLIB_ROOT"):
        base = Path(os.environ["MATHLIB_ROOT"]).resolve()
        packages = json.loads((base / "lake-manifest.json").read_text())["packages"]
        pins = json.loads((ROOT / "dependency-pins.json").read_text())
        declared = {p["name"]: p["rev"] for p in packages}
        check(len(declared) == len(packages) and declared == pins
              and pins["mathlib"] == rev, "Unexpected cache manifest")
        libs = [base / "packages" / p["name"] for p in packages]
        check(all(p.is_dir() or p.name == "Cli" for p in libs), "Missing package")
        check((base / "packages/mathlib/Mathlib/Tactic.olean").is_file(),
              "Missing compiled mathlib")
        return [p for p in libs if p.is_dir()]
    check("M" in os.environ, "Set M or MATHLIB_ROOT")
    M = Path(os.environ["M"]).resolve()
    found = run("git", "--no-optional-locks", "-C", M, "rev-parse", "HEAD")
    check(found == rev, f"Expected mathlib {rev}, got {found!r}")
    check(not run("git", "--no-optional-locks", "-C", M, "status", "--porcelain",
                  "--untracked-files=no"), "Tracked mathlib files have changed")
    lib = M / ".lake" / "build" / "lib" / "lean"
    check((lib / "Mathlib" / "Tactic.olean").is_file(), "Build the pinned mathlib first")
    deps = sorted((M / ".lake" / "packages").glob("*/.lake/build/lib/lean"))
    return [lib] + deps


def main(cache):
    v = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    version = run("lean", "--version")
    check(f"version {v}," in version, version)
    rev = (ROOT / "mathlib-revision").read_text().strip()
    files = sources()
    names = order(files)
    deps = libraries(rev)
    for dep in deps:
        for rel in files.values():
            check(not (dep / rel.with_suffix(".olean")).exists(),
                  f"Dependency shadows project file {rel}")
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [cache, *deps]))
    fingerprint = digest(files)
    print(f"{version}\nmathlib {rev}\nLean sources SHA-256 {fingerprint}", flush=True)
    for m in names:
        target = cache / files[m].with_suffix(".olean")
        target.parent.mkdir(exist_ok=True, parents=True)
        print("Compile", m, flush=True)
        out = run("lean", "-j2", "-o", target, files[m])
        if m == "Audit":
            audit(out, files[m])
        else:
            check(not out, f"Unexpected compiler messages for {m}\n{out}")
    for m in names:
        out = run("leanchecker", "-v", m)
        check(out == f"replaying {m}", f"Unexpected replay for {m}\n{out}")
        print(out, flush=True)
    print("Checking aggregate OnlineSharing in a fresh environment.", flush=True)
    result = run("leanchecker", "--fresh", "-v", "OnlineSharing")
    check("replaying OnlineSharing with --fresh" in result.splitlines(), "No aggregate replay confirmation")
    print("Aggregate kernel replay passed.", flush=True)
    check(digest(sources()) == fingerprint, "Sources changed during replay")
    print(f"PASS. Built and replayed {len(names)} project modules.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="sharing-") as scratch:
        main(Path(scratch))
