"""Independent word DP, recurrence checks and the normalized Hardin table."""

from collections import Counter
from hashlib import sha256
from itertools import product
from math import factorial
from pathlib import Path
from sys import argv


def literal(k, n):
    """Generate words from left to right with the exact last pair."""
    alphabet = range(k + 1)
    states = Counter((sorted(triple)[1], *triple[1:])
                     for triple in product(alphabet, repeat=3))
    for _ in range(n):
        yield sum(states.values())
        new = Counter()
        for (m, a, b), count in states.items():
            for c in alphabet:
                median = sorted((a, b, c))[1]
                if median >= m:
                    new[median, b, c] += count
        states = new


def column(k, n):
    """Compute suffix counts at remaining lengths 0 through n."""
    level = [(1, r, 1, 1, r, r, r) for r in range(k + 1)]
    for _ in range(n + 1):
        u = v = 0
        for r, (le, lh, el, ee, eh, hl, he) in enumerate(level):
            l = k - r
            level[r] = (ee + eh, he + u, le + lh, l * el + ee + eh,
                        l * hl + he + u, r * le + v, r * (l * el + ee) + v)
            u += ee + eh + he
            v += (r + 1) * le + lh
        yield u


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def polynomial(k):
    end = [-k, 0, -1, 1]
    poly = multiply(end, end)
    for l in range(1, k):
        p = l * (k - l)
        poly = multiply(poly, [p*p, p*p, -p, -p, -2*p-k, 0, -1, 1])
    assert len(poly) == 7*k and poly[-1] == 1
    assert poly[0] == k**2 * factorial(k-1)**4
    return poly


def check_rows():
    for k in range(6):
        _, a, b, c = column(k, 3)
        assert a == (k + 1)**3
        assert 3*b == 2*k**4 + 10*k**3 + 16*k**2 + 11*k + 3
        assert 30*c == 13*k**5 + 90*k**4 + 220*k**3 + 240*k**2 + 127*k + 30


def table():
    columns = {k: list(column(k, 142-k)) for k in range(1, 142)}
    lines = []
    for diagonal in range(1, 142):
        for n in range(1, diagonal + 1):
            k = diagonal + 1 - n
            lines.append(f"{len(lines)+1} {columns[k][n]}\n")
            if len(lines) == 9999:
                return "".join(lines)


def main():
    check_rows()
    assert polynomial(1) == [1, 0, 2, -2, 1, -2, 1]
    for k in range(1, 10):
        values = list(column(k, 120))
        assert values[1:] == list(literal(k, 120))
        coefficients = polynomial(k)
        for n in range(len(values) - len(coefficients) + 1):
            assert sum(x * values[n+i] for i, x in enumerate(coefficients)) == 0
    print("Three row identities, 1080 literal word counts and nine recurrences agree.")
    data = table()
    assert sha256(data.encode()).hexdigest() == (
        "6f7a39ed7b3511ac47180ce4926ea8a13c40424a5af6b9b0e5392efd8fbd71f6")
    if len(argv) > 1:
        assert data == Path(argv[1]).read_text()
    print("All 9999 table entries agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    main()
