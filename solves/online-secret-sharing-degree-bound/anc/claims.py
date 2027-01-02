"""Compile exact and deliberately altered uses of the public Lean theorems.

Invoking this file normally performs the full clean replay first. The control
source changes one conclusion per example, leaving its proof term unchanged.
A rejected example is a type-sensitivity check, not a mathematical disproof.
"""
from importlib.util import spec_from_file_location, module_from_spec
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent / "lean"
HEADER = """import OnlineSharing
open OnlineSharing Hyper Layered Filter Topology
open scoped Classical
"""
CASES = [
    ("common additive limit", "", "Tendsto (fun m : ℕ ↦ ((m:ℝ)+5) * universalSaving (m+5)) atTop (𝓝 (1/2))",
     "additive_limits.1", "1/2", "1/4"),
    ("informed additive limit", "", "Tendsto (fun m : ℕ ↦ ((m:ℝ)+5) * informedSaving (m+5)) atTop (𝓝 (1/2))",
     "additive_limits.2", "1/2", "1/4"),
    ("common fractional limit", "", "Tendsto (fun m : ℕ ↦ ((m:ℝ)+5) * universalFraction (m+5)) atTop (𝓝 (1/4))",
     "relative_limits.1", "1/4", "1/2"),
    ("informed fractional limit", "", "Tendsto (fun m : ℕ ↦ ((m:ℝ)+5) * informedFraction (m+5)) atTop (𝓝 (1/4))",
     "relative_limits.2", "1/4", "1/2"),
    ("common cap reduction", "(δ : ℝ)", "PairBridge.uniform 7 δ ↔ universal 7 2 (2-δ)",
     "common_iff_two (n:=7) (δ:=δ) le_rfl", "universal 7 2", "universal 7 3"),
    ("family quantifier", "(δ : ℝ)", "Informed 7 δ ↔ Tailored 7 2 (2-δ)",
     "known_iff_two (n:=7) (δ:=δ) le_rfl", "Tailored", "universal"),
    ("uniform saving", "(n : ℕ) [NeZero n] (h : 5 ≤ n)", "1 / (2*(n:ℝ)-4) ≤ universalSaving n",
     "(guarantees h).1", "-4", "-3"),
    ("uniform ceiling", "(n : ℕ) [NeZero n] (h : 5 ≤ n)", "universalSaving n ≤ 4 / (8*(n:ℝ)-23)",
     "(guarantees h).2.1", "-23", "-22"),
    ("path ceiling", "(n : ℕ) [NeZero n] (h : 5 ≤ n)", "informedSaving n ≤ 1 / (2*(n:ℝ)-6)",
     "(guarantees h).2.2.2.2", "-6", "-5"),
    ("graph price", "(n : ℕ)", "graphPrice n = 2 - 1/(2*(n:ℝ)-6)",
     "(rfl : graphPrice n = 2 - 1/(2*(n:ℝ)-6))", "-6", "-5"),
    ("conditional redraw", "(t : ℝ) (h : ThreeGroups.Common 5 t)", "30/17 ≤ t",
     "triple_five h", "30/17", "9/5"),
    ("one symbol", "(n K : ℕ) [NeZero n] (hn : 5 ≤ n) (hk : 0 < K) (h : ThreeGroups.Common n (2-1/(K:ℝ)))",
     "2*n-5 ≤ K", "needed hn hk h", "2*n-5", "2*n-4"),
    ("grid incidence", "(e : Site 3 1 5 ≃ Fin 75) (w : Wide 3 5)", "Regular (grid e) 3 3",
     "geometry e w", "3 3", "3 4"),
    ("grid offline", "(e : Site 3 1 5 ≃ Fin 75) (w : Wide 3 5)", "ExactOffline (grid e) 3",
     "exact_offline e w", ") 3", ") 2"),
    ("simultaneous costs", "(r d N : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)",
     "∃ n : ℕ, ∃ _ : NeZero n, N ≤ n ∧ ∃ T : Family n, Regular T r d ∧ ExactOffline T d ∧ NearDegree T d ε",
     "extremal hr hd h N", "NearDegree T d", "NearDegree T (d+1)"),
]


def example_source(change):
    result=HEADER
    for name,params,goal,proof,original,altered in CASES:
        if goal.count(original)!=1:
            raise ValueError(name)
        if change:
            goal=goal.replace(original,altered)
        result+=f"example {params} : {goal} := {proof}\n"
    return result


def checks(cache):
    """The external objects and empty scratch space are separate from the sources."""
    path = os.environ["LEAN_PATH"].split(os.pathsep)
    if Path(path[0]).resolve()!=cache.resolve() or not (cache/"OnlineSharing.olean").is_file():
        raise RuntimeError("Expected the clean replay objects first in LEAN_PATH")
    with TemporaryDirectory(prefix="claims-") as work:
        for change in [False, True]:
            src=Path(work)/("Altered.lean" if change else "Expected.lean")
            src.write_text(example_source(change))
            print(src.name,sha256(src.read_bytes()).hexdigest(),flush=True)
            p=subprocess.run(["lean","-j2",src.name],cwd=work,text=True,stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            output=p.stdout
            if not change:
                if p.returncode!=0 or output.strip():
                    raise RuntimeError(output[:3000])
                print(f"Accepted {len(CASES)} exact callers.",flush=True)
                continue
            actual=re.findall(r"(?m)^Altered\.lean:(\d+):\d+: error(?:\([^\n]*\))?: ([^\n]*)",output)
            first=HEADER.count("\n")+1
            if (p.returncode!=1 or "warning:" in output or
                len(re.findall(r"(?m)^Altered\.lean:",output))!=len(CASES) or
                [int(i) for i,_ in actual]!=list(range(first,first+len(CASES))) or
                not all("type mismatch" in msg.lower() for _,msg in actual)):
                raise RuntimeError(output[:3700])
            for (label,*_), (i,msg) in zip(CASES,actual):
                print(f"Rejected {label} (type mismatch at line {i}).")
            print(f"PASS. Rejected all {len(CASES)} altered callers.")


if __name__=="__main__":
    spec=spec_from_file_location("replay",BASE/"replay.py")
    runner=module_from_spec(spec)
    spec.loader.exec_module(runner)
    with TemporaryDirectory(prefix="sharing-") as tmp:
        runner.main(Path(tmp))
        checks(Path(tmp))
