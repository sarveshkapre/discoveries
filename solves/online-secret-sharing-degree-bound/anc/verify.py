"""Check the saved replay and optionally run the independent finite programs."""
import argparse
import hashlib
import json
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def require(test, detail):
    if not test:
        raise SystemExit(detail)


def saved():
    listing = ROOT / "SHA256SUMS"
    require(listing.is_file() and not listing.is_symlink(), "Missing manifest")
    checksums = listing.read_text().splitlines()
    entries = {}
    for row in checksums:
        part = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)",row)
        require(part is not None, "Malformed checksum record")
        value, name = part.groups()
        rel = Path(name)
        require(not rel.is_absolute() and ".." not in rel.parts and rel.as_posix()==name
                and name not in entries, "Invalid or repeated entry: " + name)
        entries[name] = value
    files = []
    for path in ROOT.rglob("*"):
        rel = path.relative_to(ROOT)
        if rel.parts[0]=="tmp":
            continue
        require(not path.is_symlink() and (path.is_file() or path.is_dir()), "Unexpected entry: "+str(rel))
        if path.is_file() and path != listing:
            files.append(rel.as_posix())
    require(sorted(files)==list(entries), "Manifest missing, unsorted or incomplete")
    for name,value in entries.items():
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == value, name)
    print(f"{len(checksums)} files match the manifest.", flush=True)
    src = ROOT / "lean"
    recorded = (ROOT / "verification/lean.txt").read_text()
    v = (src/"lean-toolchain").read_text().strip().split(":v")[-1]
    rev = (src/"mathlib-revision").read_text().strip()
    require(v=="4.33.1" and f"version {v}," in recorded.splitlines()[0], "Wrong Lean version")
    require(rev==json.loads((src/"dependency-pins.json").read_text())["mathlib"]
            and recorded.splitlines()[1] == "mathlib "+rev, "Wrong mathlib revision")
    files = sorted(p.relative_to(src) for p in src.rglob("*.lean"))
    names = sorted(".".join(p.with_suffix("").parts) for p in files)
    digest = hashlib.sha256()
    for f in files:
        digest.update(f.as_posix().encode() + b"\0" + (src / f).read_bytes() + b"\0")
    require("Lean sources SHA-256 " + digest.hexdigest() in recorded, "Sources differ.")
    for phase in ("Compile", "replaying"):
        require(sorted(re.findall("^" + phase + r" (\S+)$", recorded, re.M)) == names, phase)
    audits = re.findall("^#print axioms (.+)$", (src / "Audit.lean").read_text(), re.M)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^]]+)\]$", recorded, re.M)
    require([n for n, _ in reports] == audits and len(set(audits)) == 83, "Audit mismatch.")
    for name, axioms in reports:
        require(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name)
    require(len(files) == 216 and recorded.rstrip().endswith(
        "PASS. Built and replayed 216 project modules."), "Replay incomplete.")
    require("Axiom reports checked: 83" in recorded.splitlines(), "Missing axiom total")
    require(recorded.splitlines()[-3:-1] == [
        "Checking aggregate OnlineSharing in a fresh environment.",
        "Aggregate kernel replay passed."], "Fresh replay incomplete.")
    print("All 216 Lean files match the recorded kernel checks, fresh aggregate and 83 axiom reports.",flush=True)

    callers()


def callers():
    """Derive a receipt from the exact submitted statements and proof terms."""
    sys.dont_write_bytecode = True
    spec = spec_from_file_location("sharing_controls", ROOT/"claims.py")
    ctl = module_from_spec(spec)
    spec.loader.exec_module(ctl)
    good, altered = ctl.example_source(False), ctl.example_source(True)
    labels = [row[0] for row in ctl.CASES]
    require(len(labels)==len(set(labels))==15, "Caller count")
    count = ctl.HEADER.count("\n")
    a, b = good.splitlines(), altered.splitlines()
    require(len(a)==len(b)==count+len(labels) and a[:count]==b[:count], "Caller header or length")
    for x, y in zip(a[count:], b[count:]):
        require(x!=y and x.startswith("example ") and x.rsplit(" := ",1)[1]==y.rsplit(" := ",1)[1],
                "Expected a change of type only")
    receipt = ["Expected.lean " + hashlib.sha256(good.encode()).hexdigest(),
               f"Accepted {len(labels)} exact callers.",
               "Altered.lean " + hashlib.sha256(altered.encode()).hexdigest()]
    receipt.extend(f"Rejected {tag} (type mismatch at line {i})."
                   for i,tag in enumerate(labels, count+1))
    receipt.append(f"PASS. Rejected all {len(labels)} altered callers.")
    require(receipt==(ROOT/"verification/claims.txt").read_text().splitlines(), "Caller receipt mismatch")
    print("15 exact and 15 altered callers match the saved test-input digests and outcomes.", flush=True)


def finite():
    for name in ("prices", "offline", "projections", "grid", "prefix5", "small_tables", "four", "frontier", "exact",
                 "middle", "triangle", "pair"):
        print(f"Running {name}", flush=True)
        args = ["8"] if name == "frontier" else []
        result = subprocess.run([sys.executable, "-E", "-s", "-B",
                                 str(ROOT / "tests" / (name + ".py")), *args],
                                cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="", flush=True)
        require(result.stdout == (ROOT / "verification" / (name + ".txt")).read_text(),
                "Inspect changed output for " + name)
    print("All 12 finite checks passed and reproduced the saved output.")


if __name__ == "__main__":
    require(__debug__ and sys.version_info >= (3,10), "Use Python 3.10 or later with assertions enabled.")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--finite", action="store_true", help="also run all finite tests")
    saved()
    if cli.parse_args().finite:
        finite()
