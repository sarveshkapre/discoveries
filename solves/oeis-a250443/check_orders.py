"""Independent checks via three different representations. Standard library only."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
from sys import argv


def halves(n):
    return n//2, n-n//2


@lru_cache(None)
def box(a, b, q):
    # MacMahon's product, telescoped in the first dimension.
    numer = prod(a+i+j-1 for i in range(1, b+1) for j in range(1, q+1))
    denom = prod(i+j-1 for i in range(1, b+1) for j in range(1, q+1))
    assert numer % denom == 0
    return numer // denom


def count(q, width, rows):
    return prod(box(a, b, q) for a in halves(rows) for b in halves(width))


def direct(q, width, depth):
    """Literal sliding sums. A state is the last two full rows."""
    rows = [x for x in product(range(q+1), repeat=width)
            if all(i+j <= j+k for i, j, k in zip(x, x[1:], x[2:]))]
    pairs = Counter(product(rows, repeat=2))
    yield len(rows)
    yield sum(pairs.values())
    steps = {(x, y): [z for z in rows
                      if all(i+j <= j+k for i, j, k in zip(x, y, z))]
             for x, y in pairs}
    for _ in range(3, depth+1):
        nxt = Counter()
        for (x, y), ways in pairs.items():
            for z in steps[x, y]:
                nxt[y, z] += ways
        pairs = nxt
        yield sum(pairs.values())


def check_algebra(q, w):
    d = q*w
    a = [count(q, w, t) for t in range(4*d+12)]
    for _ in range(2):
        a = [y-x for x, y in zip(a, a[1:])]
    for _ in range(2*d-2):
        a = [y-x for x, y in zip(a, a[2:])]
    assert len(a) == 14 and a == a[:2]*7
    assert a[0] > a[1] > 0
    assert a[1]*d == a[0]*(d-1)


def check_table(q, file):
    i, w, r = 0, 2, 2
    for line in Path(file).read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        idx, value = map(int, line.split())
        i += 1
        assert idx == i and value == count(q, w, r), (i, q, w, r)
        r, w = (2, r+1) if w == 2 else (r+1, w-1)
    print(f"Checked {i} entries for q = {q}.")


def main():
    for q in range(1, 4):
        for w in range(2, 5):
            if (q, w) == (3, 4):
                continue
            for r, a in enumerate(direct(q, w, 12), 1):
                assert a == count(q, w, r)
    print("96 literal row transfers agree with the box product.")
    for q in range(1, 7):
        for w in range(2, 17):
            check_algebra(q, w)
    print("90 parity and degree checks passed.")
    for file in argv[1:]:
        check_table({"b250432.txt": 1, "b250443.txt": 2, "b251974.txt": 3}[Path(file).name], file)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    main()
