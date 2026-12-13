"""Rebuild every bundled proof from Lean source against a pinned Mathlib checkout."""
import argparse
import graphlib
import os
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import re
import subprocess
import tempfile

PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
ROOT = Path(__file__).resolve().parent
THEOREMS = (
    "GreedyQuasipolynomial.greedy_terms_exact_degree",
    "A369818.source_formula",
    "A369819.a369819_all_indices",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def rebuild(mathlib, lean, jobs, output):
    head = subprocess.check_output(["git", "-C", mathlib, "rev-parse", "HEAD"], text=True).strip()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if head != PIN or not re.search(r"version 4\.33\.1\b", version):
        raise SystemExit(f"Expected Mathlib {PIN} and Lean 4.33.1. Found {head} and {version}")
    lake = mathlib / ".lake"
    libraries = [lake / "build/lib/lean", *sorted((lake / "packages").glob("*/.lake/build/lib/lean"))]
    if not (libraries[0] / "Mathlib.olean").is_file():
        raise SystemExit("Populate the pinned Mathlib cache first (see README).")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [output, *libraries])))
    source = ROOT / "Proof"
    modules = {p.stem: p for p in source.glob("*.lean")}
    graph = graphlib.TopologicalSorter()
    for name, path in modules.items():
        deps = [d for line in path.read_text().splitlines() if line.startswith("import ")
                for d in line[7:].split() if d in modules]
        graph.add(name, *deps)
    graph.prepare()

    def compile_one(name):
        result = subprocess.run([lean, "-j1", "-DautoImplicit=false", "-o", output / (name + ".olean"),
                                 modules[name].name], cwd=source, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or "declaration uses 'sorry'" in result.stdout:
            raise RuntimeError(f"{name}\n{result.stdout}")

    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        done_count = 0
        while graph.is_active():
            for name in sorted(graph.get_ready()):
                pending[pool.submit(compile_one, name)] = name
            finished, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in finished:
                future.result()
                graph.done(pending.pop(future))
                done_count += 1
                if done_count % 10 == 0:
                    print(f"{done_count}/{len(modules)} modules compiled", flush=True)
    audit = output / "Audit.lean"
    audit.write_text("import Degree\nimport Quartic\nimport AllIndices\n" +
                     "".join(f"#print axioms {name}\n" for name in THEOREMS))
    result = subprocess.check_output([lean, "-j1", "-DautoImplicit=false", audit.name],
                                     cwd=output, env=env, text=True)
    for name in THEOREMS:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", result)
        if match is None or {a.strip() for a in match[1].split(",")} != ALLOWED:
            raise RuntimeError("Unexpected theorem audit:\n" + result)
    print(result.strip())
    print(f"PASS: {len(modules)} source modules, three theorem audits; {version}; Mathlib {head}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="greedy-bh-replay-") as work:
        rebuild(args.mathlib.resolve(), args.lean, args.jobs, Path(work))
