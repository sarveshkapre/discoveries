"""Check coverage and consistency of the Lean transcripts.

Use no arguments for the distributed logs. To inspect a new run, pass
the core transcript and the clients subdirectory, in that order.
This is a text and source check. It does not invoke the Lean kernel.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"
CHECKS = ROOT / "checks"
LOGS = ROOT / "logs"
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
UNEXPECTED = re.compile(r"\b(?:sorry|admit|native_decide|unsafe|ofReduceBool|ofReduceNat|"
                       r"implemented_by|extern|run_tac)\b|^(?:axiom|opaque|postulate|partial def)\s", re.M)


def source_inputs():
    sources = (LOGS / "sources.txt").read_text()
    rows = re.findall(
        r"PR (\d+)\s+solves/oeis-a(\d+)/(A\d+\.lean)\n"
        r"Original SHA-256 ([0-9a-f]{64})\n"
        r"Original bytes (\d+)\s+Appended bytes (\d+)\s+Current bytes (\d+)", sources)
    assert [p[0] for p in rows] == ["165", "166", "167", "187"]
    for pr, seq, filename, sha, length, extra, total in rows:
        assert filename == f"A{seq}.lean"
        data = (PROOFS / filename).read_bytes()
        assert len(data) == int(total) == int(length) + int(extra), pr
        assert hashlib.sha256(data[:int(length)]).hexdigest() == sha, pr
    print("All four archived source prefixes agree with their recorded lengths and SHA-256 hashes.")


def dependency_order():
    order = (PROOFS / "reproduce.sh").read_text().split('mods="')[1].split('"')[0].split()
    assert len(order) == len(set(order)) == 54 and order[-1] == "Audit"
    assert set(order) == {p.stem for p in PROOFS.glob("*.lean")}
    toml = (PROOFS / "lakefile.toml").read_text()
    assert re.findall(r'"(\w+)"', toml.split("roots = [")[1]) == order
    assert (PROOFS / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
    pkgs = json.loads((PROOFS / "lake-manifest.json").read_text())
    assert pkgs["name"] == "three_papers" and len(pkgs["packages"]) == 9
    assert [p["rev"] for p in pkgs["packages"] if p["name"] == "mathlib"] == [PIN] and PIN in toml
    needed = {"Audit"}
    for name in reversed(order):
        assert name in needed, name
        src = (PROOFS / f"{name}.lean").read_text()
        assert not UNEXPECTED.search(src), name
        for dep in re.findall(r"^import (\S+)", src, re.M):
            if dep in order:
                assert order.index(dep) < order.index(name)
                needed.add(dep)
            else:
                assert dep.startswith("Mathlib."), dep
    print(f"All {len(order)} modules occur in the dependency closure of Audit in build order.")
    return order


def dependencies(log, names):
    assert not re.search(r"error:|warning:|sorryAx|panic|failed|command not found", log, re.I)
    rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                      log, re.M)
    assert [a for a, _ in rows] == names, "missing, duplicate or unexpected declaration"
    used = {ax for _, axiom_list in rows if axiom_list for ax in axiom_list.split(", ")}
    assert used <= STANDARD, used - STANDARD
    return used


def replay(core=LOGS / "proof-replay.txt", clients=LOGS):
    source_inputs()
    order = dependency_order()
    script = (PROOFS / "Audit.lean").read_text()
    checked = re.findall(r"^#check (\S+)$", script, re.M)
    assert len(checked) == len(set(checked)) == 95
    assert checked == re.findall(r"^#print axioms (\S+)$", script, re.M)
    log = core.read_text()
    assert "Lean (version 4.33.1," in log and f"Pinned mathlib4 {PIN}" in log
    assert re.findall(r"^Checking (\w+)$", log, re.M) == order
    used = dependencies(log, checked)
    assert log.count("replaying Audit with --fresh") == log.count("Fresh replay PASS") == 1
    assert re.findall(r"^replaying (\w+)$", log, re.M) == order, "incomplete core replay"
    assert log.endswith("Individual replay PASS\n")
    print("Core transcript records 95 declarations, a fresh replay of Audit and 54 named replays.")
    for name, stem, namespace, count in [
        ("Downstream", "downstream", "Examples", 8),
        ("AlmostSquares", "almost-squares", "LastEven.Products", 2),
    ]:
        src = (CHECKS / f"{name}.lean").read_text()
        assert not UNEXPECTED.search(src), name
        items = [namespace + "." + n for n in re.findall(r"^#print axioms (\S+)$", src, re.M)]
        assert len(items) == len(set(items)) == count
        assert not set(checked).intersection(items)
        data = (clients / f"{stem}.txt").read_text()
        assert re.findall(r"^replaying (\w+)$", data, re.M) == [name]
        if name == "AlmostSquares":
            assert "replaying AlmostSquares with --fresh\nFresh replay PASS\n" in data
        used.update(dependencies(data, items))
        checked.extend(items)
        print(f"{name} records {count} declarations and a named replay."
              + (" Fresh replay also recorded." if name == "AlmostSquares" else ""))
    assert len(checked) == 105 and used == STANDARD
    print("All 105 distinct declarations use only these axioms or a subset of them.")
    print(", ".join(sorted(used)))
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    if len(sys.argv) not in (1, 3):
        raise SystemExit("Usage: python3 checks/replay_log.py [CORE_LOG CLIENTS_DIR]")
    replay(*map(Path, sys.argv[1:]))
