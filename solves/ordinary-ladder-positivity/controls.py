"""Independent and round-trip checks. Run with Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, permutations, combinations
from math import comb, gcd, factorial, prod
from random import Random

from inverse import forward, realize
from ladder import elementary_row, partitions, power_rows


def compositions(n):
    if n == 0:
        yield ()
    else:
        for i in range(1, n+1):
            for tail in compositions(n-i):
                yield (i, *tail)


def direct(groups):
    """Deduplicate orientations by their sets of ordered adjacent pairs."""
    cols = [i for i, s in enumerate(groups) for _ in range(s)]
    states = set()
    for order in permutations(range(len(cols))):
        states.add(frozenset((i, j) for i, j in combinations(order, 2)
                             if abs(cols[i]-cols[j]) <= 1))
    k = (len(groups)+1)//2
    h = Counter(len(cols)-len({i for i, j in arcs}) for arcs in states)
    total = prod(map(factorial, groups)) * prod(comb(i+j, i) for i, j in zip(groups, groups[1:]))
    assert len(states) == total and min(h) == 1 and max(h) == k
    return [Q(h[i], total) for i in range(k+1)], total


def test_paths():
    maps = orients = cases = 0
    for m in range(1, 8):
        for s in compositions(m):
            h, total = direct(s)
            assert h == forward(s)[0]
            orients += total
            maps += 1
    print("direct orientation counts", maps, "paths,", orients, "orientations")
    for n in range(1, 8):
        for s in product(range(1, 4), repeat=n):
            poly, previous = forward(s)
            assert len(poly) == 1 + (n+1)//2
            assert realize(poly, n, previous) == tuple(v//gcd(*s) for v in s)
            for m in (2*len(poly)-3, 2*len(poly)-2):
                v = realize(poly, m)
                assert forward(v)[0] == poly and len(v) == m
            cases += 1
    print("interlacer and both canonical reconstructions", cases, "paths")
    for n in range(1, 26):
        for s in [1, 2, 3, 12]:
            actual = forward((s,)*n)[0]
            assert actual == [0]+[Q(comb(n, j), 2**(n-1)) for j in range(1, n+1, 2)]
    print("equal column formulas", 25*4)
    invalid = [[0, 1, 2, 1], [0, 1, 1, 1], [0, 0, 1], [0, -1, 2], [1, 1, 1]]
    for bad in invalid:
        for n in (2*len(bad)-3, 2*len(bad)-2):
            try:
                realize([Q(v, sum(bad)) for v in bad], n)
            except ValueError:
                continue
            raise AssertionError("accepted invalid input")
    print("rejections", 2*len(invalid))
    target = [Q(i, 5) for i in (0, 1, 3, 1)]
    assert realize(target, 5) == (2, 1, 3, 2, 4)
    print("irrational roots, integer sizes", realize(target, 5), realize(target, 6))


def test_coefficients():
    # SHA-256 of the 74 data terms of OEIS A321982 (Gus Wiseman),
    # joined by commas without spaces or trailing newline.
    ref = "0dec9fd64cd244dde386474ec3243c494e8524570bf35109b7c5d94d97db885f"
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
    initial = []
    for n, powers in power_rows(5):
        row = elementary_row(powers)
        by_heinz = sorted(partitions(2*n), key=lambda p: prod(primes[j-1] for j in p))
        initial.extend(row.get(lam, 0) for lam in by_heinz)
    assert sha256(",".join(map(str, initial[:74])).encode()).hexdigest() == ref
    print("A321982 initial terms", 74)


def test_colorings():
    rng = Random(321982)
    for colors in range(3, 7):
        pairs = list(combinations(range(colors), 2))
        ordered = list(permutations(range(colors), 2))
        weights = [rng.randrange(1, 8) for i in range(colors)]

        def wt(pair):
            return prod(weights[i] for i in pair)
        full = {p: wt(p) for p in ordered}
        blocks = {p: wt(p) for p in pairs}
        lengths = {}
        for n in range(1, 10):
            lengths[n] = sum(blocks.values())
            total = sum(prod(lengths[i] for i in c) for c in compositions(n))
            assert sum(full.values()) == 2*total
            full = {p: wt(p)*sum(v for q, v in full.items()
                                 if p[0] != q[0] and p[1] != q[1]) for p in ordered}
            blocks = {p: wt(p)*sum(v for q, v in blocks.items()
                                   if set(p).isdisjoint(q)) for p in pairs}
    print("weighted ladder composition comparisons", 36)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use plain Python, without -O.")
    test_coefficients()
    test_colorings()
    test_paths()
