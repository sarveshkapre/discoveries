"""Check a complete enumeration of loopless omissions at orders 3 to 15.

Run python3 verify.py 13 to rebuild orders 3 through 13, or raise the
argument to 15 for the two expensive sweeps. Requires C++17 and Python 3.10+.
No saved enumeration is used by default.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from gap39 import constants, prediction

here = Path(__file__).resolve().parent


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for length in range(minimum, n+1):
        for tail in partitions(n - length, length):
            yield (length, *tail)


def burnside(n):
    result = Fraction()
    for cycle_type in partitions(n):
        counts = Counter(cycle_type)
        # The image of one representative of a cycle of length l is fixed by
        # permutation^l. Exclude the representative itself to forbid loops.
        fixed = prod((sum(d*m for d,m in counts.items() if length % d == 0) - 1)**copies
                     for length,copies in counts.items())
        stabilizer = prod(length**copies * factorial(copies) for length,copies in counts.items())
        result += Fraction(fixed, stabilizer)
    assert result.denominator == 1
    return int(result)


def common_count(n):
    m = n-1
    # Cycle decomposition followed by a labeled forest rooted at the cycle.
    conn = sum(comb(m,k)*factorial(k-1)*(1 if k==m else k*m**(m-k-1)) for k in range(2,m+1))
    return (n-2)*conn


def signature(p):
    """Reconstruct the directed cycles by pruning leaves in the input map."""
    inputs = [[] for i in p]
    pending = [0] * len(p)
    for i, j in enumerate(p):
        assert 0 <= j < len(p) and j != i
        pending[j] += 1
    leaves = [i for i, k in enumerate(pending) if not k]

    def root(i):
        return "(" + "".join(sorted(inputs[i])) + ")"

    while leaves:
        i = leaves.pop()
        j = p[i]
        inputs[j].append(root(i))
        pending[j] -= 1
        if not pending[j]:
            leaves.append(j)
    components = []
    for i in range(len(p)):
        if not pending[i]:
            continue
        j = i
        cycle = []
        while pending[j]:
            assert pending[j] == 1
            pending[j] = 0
            cycle.append(root(j))
            j = p[j]
        assert j == i and len(cycle) >= 2
        components.append(min("".join(cycle[k:]+cycle[:k]) for k in range(len(cycle))))
    return "|".join(sorted(components))


def brute(n):
    """Test all labelled omission maps against all connected loopless maps."""
    maps = list(product(*([y for y in range(n) if y != x] for x in range(n))))
    connected = []
    for f in maps:
        vertices = {0}
        while True:
            neighbors = vertices | {f[x] for x in vertices} | {x for x in range(n) if f[x] in vertices}
            if neighbors == vertices:
                break
            vertices = neighbors
        if len(vertices) == n:
            connected.append(f)
    by_shape = {}
    for p in maps:
        v = sum(all(a != b for a, b in zip(p, f)) for f in connected)
        assert by_shape.setdefault(signature(p), v) == v
    return by_shape


def check(n, lines):
    assert 3 <= n <= 15 and __debug__
    top = common_count(n)
    if n >= 5:
        M, gap, *_ = constants(n - 1)
        assert top == M
        second = M-gap
    elif n == 4:
        second = 15
    else:
        second = None
    seen = {}
    totals = Counter()
    scope = Counter()
    digest = sha256()
    for row in lines:
        digest.update(row)
        c, *p = map(int, row.split())
        assert len(p) == n and 0 <= c <= top
        sig = signature(p)
        assert sig not in seen
        seen[sig] = c
        totals[c] += 1
        if n >= 5:
            expected, label = prediction(p)
            if expected is not None:
                assert c == expected
            assert (c == top) == (label in ("star", "triangle"))
            assert (c == second) == (label == "split")
            scope[label] += 1
    assert len(seen) == burnside(n)
    if n <= 5:
        assert seen == brute(n)
    assert totals[top] == 2
    if second is None:
        assert n == 3 and len(totals) == 1
    else:
        assert sorted(totals)[-2] == second
        assert totals[second] == (3 if n == 4 else 1 if n == 5 else 2)
    return (n, len(seen), top, totals[top], second, totals[second],
            sum(scope.values())-scope["outside"], digest.hexdigest())


def sweep(n, exe):
    with subprocess.Popen([sys.executable, "-IB", str(here/"shapes.py"), str(n)],
                          stdout=subprocess.PIPE) as shapes:
        with subprocess.Popen([str(exe), str(n)], stdin=shapes.stdout,
                              stdout=subprocess.PIPE) as counts:
            shapes.stdout.close()
            out = check(n, counts.stdout)
            assert counts.wait() == 0 and shapes.wait() == 0
            return out


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization.")
    parser = ArgumentParser()
    parser.add_argument("last", nargs="?", type=int, choices=range(3, 16), default=10)
    args = parser.parse_args()
    print("n shapes maximum ways second ways in_scope sha256")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"rank"
        subprocess.run(["c++", "-O3", "-std=c++17", str(here/"rank.cpp"), "-o", str(exe)],
                       check=True)
        for n in range(3, args.last + 1):
            print(*sweep(n, exe), flush=True)


if __name__ == "__main__":
    main()
