"""Run both proofs and compare all (length, gain, mask) triples of cost <= 2."""

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from grid_visits import check_gaps, enumerate_runs, graph, test_splits


def main():
    free, shared = graph()
    check_gaps(free)
    left = test_splits(enumerate_runs(free, shared))
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "independent"
        subprocess.run(["c++", "-O3", "-std=c++17", "independent.cpp", "-o", binary],
                       check=True)
        output = subprocess.check_output([binary, "--masks"], text=True)
    print(output.split("mask ", 1)[0].strip())
    right = {tuple(map(int, line.split()[1:]))
             for line in output.splitlines() if line.startswith("mask ")}
    if left != right:
        raise AssertionError(f"{len(left ^ right)} mismatches")
    print(f"Verified 30 as the upper bound. Both searches agree on all {len(left):,} triples.")


if __name__ == "__main__":
    main()
