"""Finite stress tests for the strict capacity inequality. Python 3.9+."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "oeis-a075100"))
from check_words import all_programs, program, words


def check():
    # If a two-letter product t is the only shorter intermediate, the
    # reachable words at any one higher length number at most four.
    for t in words(2):
        base = words(1) | {t}
        for length in (3, 4):
            products = {a + b for a in base for b in base if len(a + b) == length}
            assert len(products) <= 4

    pools = list(all_programs(4))
    minimum = min(map(len, pools))
    assert [p for p in pools if len(p) == minimum] == [words(2)]
    print(f"All {len(pools)} feasible pools for length 4 have a unique minimum pool.")

    # Test every potentially optimal allocation using a constructive upper
    # bound on cost(n). Allow ties and omit at least one middle word.
    cases = 0
    for n in range(3, 11):
        N, c = 2**n, len(program(n))
        for missing in range(1, N + 1):
            for short in range(1, c + missing + 1):
                long = c + missing - short
                cap = max(2, short) if short <= 4 else max(4, short - 2)
                assert (N - missing)**2 + 2 * cap * long < N**2
                cases += 1
    print(f"Strict cut bound holds in all {cases:,} allocations for 3 <= n <= 10.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable checks")
    check()
