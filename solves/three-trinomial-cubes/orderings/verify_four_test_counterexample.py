"""Exact certificate for the four failing products and one further exclusion."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
from runpy import run_path

log_lower = run_path(str(Path(__file__).with_name("verify_four_test_region.py")))["log_lower"]

REFERENCE = (0, 1, 12, 2, 13, 14, 3, 15, 16)
SUPPORT = (0, 1, 150000, 30, 150066, 150224, 240, 150940, 150980)
TERMS = [t for start in (0, 3, 6) for t in combinations_with_replacement(range(start, start+3), 3)]
ROWS = ((0, 2, 4), (3, 6, 7), (5, 8, 9), (13, 16, 17), (14, 15, 19),
        (23, 26, 27), (24, 25, 29), (20, 21, 22), (24, 25, 26))
PAIRS = ((0, 1), (0, 2), (3, 4), (5, 6), (7, 8))
DYADIC_FLOORS = (-3, -4, -38770, -3749, 10546)


def powers(support):
    return [sum(support[k] for k in t) for t in TERMS]


def weights(e, row):
    i, j, k = row
    assert e[i] < e[j] < e[k]
    return e[k]-e[j], e[i]-e[k], e[j]-e[i]


def log_enclosure(e, heights, row):
    # log_lower returns an integer lower bound in common fixed-point units.
    # Negating the bound for the reciprocal gives an upper bound.
    i, j, k = row
    q, _, p = weights(e, row)
    lo = q*log_lower(heights[i], heights[j])+p*log_lower(heights[k], heights[j])
    hi = -q*log_lower(heights[j], heights[i])-p*log_lower(heights[j], heights[k])
    return lo, hi


def verify():
    e = powers(SUPPORT)
    order = sorted(range(30), key=e.__getitem__)
    ref = powers(REFERENCE)
    assert len(set(e)) == len(set(ref)) == 30 and order == sorted(range(30), key=ref.__getitem__)

    candidates = []
    for mask in range(512):
        signs = [(-1)**sum((mask>>i)&1 for i in term) for term in TERMS]
        if sum(signs[a]!=signs[b] for a,b in zip(order,order[1:])) >= 28:
            candidates.append(mask)
            for row in ROWS:
                v = [signs[i]*prod(1 if e[i]>e[j] else -1 for j in range(30) if j not in row)
                     for i in row]
                assert v[0] == -v[1] == v[2]
    assert candidates == [210,301]

    counts = Counter(tuple(sorted(t)) for start in (0,3,6)
                     for t in product(range(start,start+3),repeat=3))
    heights = [counts[t]*prod(abs(e[i]-z) for j,z in enumerate(e) if j!=i)
               for i,t in enumerate(TERMS)]
    bounds = [log_enclosure(e,heights,row) for row in ROWS]
    log2 = (log_lower(2,1), -log_lower(1,2))
    for (a,b),n in zip(PAIRS,DYADIC_FLOORS):
        for var in range(9):
            direction = sum(w*TERMS[i].count(var) for row in (ROWS[a],ROWS[b])
                            for i,w in zip(row,weights(e,row)))
            assert direction == 0
        assert bounds[a][0]+bounds[b][0] > max(n*v for v in log2)
        assert bounds[a][1]+bounds[b][1] < min((n+1)*v for v in log2)

    # Clear all denominators of the one common rational assignment. A common
    # input scale multiplies every cubic height by the same constant.
    scale = 463*7*10
    magnitudes = (scale,469*(scale//463),scale,scale,11*(scale//7),scale,
                  scale,11*(scale//10),scale)
    actual = [h*prod(magnitudes[i] for i in t) for t,h in zip(TERMS,heights)]
    assert all(log_enclosure(e,actual,row)[1] < 0 for row in ROWS[:7])
    print("PASS: identical strict order of 30 powers; both candidate sign masks checked.")
    print("Strict dyadic floors for the four products and the fifth pair:", DYADIC_FLOORS)
    print("One rational coefficient assignment satisfies all seven original projections.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
