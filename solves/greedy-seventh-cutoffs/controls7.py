"""Small literal comparisons and deliberate corruptions of certificate entries."""
from itertools import combinations_with_replacement
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_affine_cover as ac
import check_finite as fc
from seventh import terms


def small(h):
    w = [0]
    for pos in range(1,8):
        vals = []
        for length in range(h+1):
            row = [sum(z) for z in combinations_with_replacement(w,length)]
            assert len(row) == len(set(row))
            vals.append(set(row))
        # Cancel all common copies of the trial from two equal sums.
        # A collision remains between h old terms and a sum using s trials.
        def bad(x):
            return any(a+s*x in vals[h] for s in range(1,h+1) for a in vals[h-s])
        x = w[-1]+1
        while bad(x):
            x += 1
        w.append(x)
        assert x == terms(h)[pos-1]
    sums = [sum(z) for z in combinations_with_replacement(w,h)]
    assert len(sums) == len(set(sums))
    return w[-1]


def reject(check):
    try:
        check()
    except AssertionError:
        return
    raise AssertionError("The deliberately damaged certificate was accepted.")


def test():
    assert [small(h) for h in range(1,7)] == [7,44,218,856,2286,6876]
    print("All first seven positive terms agree with literal multiset sums at h=1..6.")
    # At h=1 the only nonempty box is the unit-width prefix endpoint.
    assert fc.chunk((1,1,b"W 1 0 0 0 0 0\nE 1\n")) == (1,1)
    for malformed in (b"W 0 0 0 0 0 0", b"W 1 -2 0 0 0 0", b"X", b"W 1 1 1 1 1 1"):
        reject(lambda: fc.chunk((1,1,malformed+b"\nE 1\n")))
    ac.CUTOFF = 4
    rows = ac.canonical_rows(0, tuple(ac.sixth_rows()))
    cap = ac.minus_one(rows[-1],rows)
    lo,hi = next(ac.expected_boxes(cap,rows))
    root = (ac.subset_sums(lo), ac.subset_sums(hi), rows, (300,0), (112,-1), 200)
    for malformed in ["X", "W 0 0 0 0 0 0", "W 1 -2 0 0 0 0", "W 1 0 0 0 0 0", "C 32 0 0 0"]:
        reject(lambda: ac.check_tree(iter([malformed]),*root))
    assert not ac.le((0,5),(1,0)) and ac.le((0,5),(1,0),200)
    print("Rejected 4 bad finite leaves and 5 impossible affine root claims.")
    print("A bound valid only from 200 is rejected at the actual cutoff of 4.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    test()
