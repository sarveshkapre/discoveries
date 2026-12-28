"""Direct exact matching, independent of the phase decomposition.

Optional argument: the local path to Hugo Pfoertner's b368121.txt.
"""
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import sys


def negative(a, b):
    """Sign test for a + b sqrt(2), using only integer arithmetic."""
    if a >= 0:
        return b < 0 and a*a < 2*b*b
    return b <= 0 or a*a > 2*b*b


def nearest(x, d):
    """Nearest integer to x sqrt(2) / d, for d = 1, 2."""
    n = isqrt(2*x*x) // d
    v = n + (8*x*x > (2*n+1)**2 * d*d)
    return v if x >= 0 else -v


def strip(x, y):
    k = y + nearest(x, 1) - x
    u = x - nearest(k, 2)
    return u, k + nearest(u, 1) - u


@lru_cache(maxsize=65536)
def matching(i, j):
    if negative(j+i, -i) != negative(i-j, j):
        return strip(i, j)
    u, v = strip(j, -i)
    return -v, u


def error(p, q):
    i, j = p
    u, v = q
    return i*i+j*j+u*u+v*v, -(i-j)*u-(i+j)*v


def less(x, y):
    return negative(x[0]-y[0], x[1]-y[1])


def best(g, h):
    """Shift minimizing the worst squared displacement."""
    costs = []
    for s in range(4):
        worst = (0, 0)
        for t in range(4):
            d = error(g[t], h[(t+s) % 4])
            if less(worst, d):
                worst = d
        costs.append(worst)
    winner, = (i for i, d in enumerate(costs)
               if all(i == j or less(d, other) for j, other in enumerate(costs)))
    assert winner in (0, 1, 3)
    return winner


@lru_cache(maxsize=65536)
def step(p):
    i, j = p
    for a, b in product((-1, 0), repeat=2):
        x, y = i+a, j+b
        g = ((x, y), (x+1, y), (x+1, y+1), (x, y+1))
        h = [matching(*u) for u in g]
        if (max(u for u, _ in h)-min(u for u, _ in h) == 1 and
                max(v for _, v in h)-min(v for _, v in h) == 1):
            return h[(g.index(p)+best(g, h)) % 4]
    return matching(i, j)


def period(p, cap):
    q = p
    for i in range(1, cap+1):
        q = step(q)
        if p == q:
            return i
    raise ValueError("did not return within the test limit")


def angle(x, y):
    """Order points at the same positive radius counterclockwise from +x."""
    return (0, -x) if y >= 0 else (1, x)


def table():
    pts = sorted(product(range(-60, 61), repeat=2),
                 key=lambda p: (p[0]**2+p[1]**2, angle(*p)))
    pos = {p: k for k, p in enumerate(pts)}
    for p in pts[:10001]:
        q = step(p)
        assert max(map(abs, q)) < 60 and q[0]**2+q[1]**2 < 60**2
        assert step((q[0], -q[1])) == (p[0], -p[1])
        assert step((p[1], -p[0])) == (q[1], -q[0])
        assert less(error(p, q), (1, 0))
        yield pos[q]


if __name__ == "__main__":
    values = list(table())
    assert values[:13] == [0, 5, 6, 7, 8, 2, 3, 4, 1, 13, 15, 17, 19]
    if len(sys.argv) == 2:
        rows = [tuple(map(int, line.split())) for line in Path(sys.argv[1]).read_text().splitlines()
                if line.strip() and not line.lstrip().startswith("#")]
        assert list(enumerate(values)) == rows[:10001]
        print("Matched b368121.txt through index 10000")
    starts = [(0, 0), (1, 0), (2, 0), (5, 0), (7, 5), (17, 4),
              (34, 2), (33, 32), (63, 16), (85, 62), (138, 47), (144, 143)]
    lengths = [period(p, 1700) for p in starts]
    assert lengths == [1, 8, 12, 60, 24, 72, 300, 264, 216, 624, 168, 1692]
    print("Verified 10001 steps and sample periods", lengths)
