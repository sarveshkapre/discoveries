"""Check the triangles by insertion, with small rows verified by permutation counts."""

from itertools import permutations
from math import comb, factorial


def counts(size):
    row = [0] * size
    for order in permutations(range(size)):
        row[sum(x > y for x, y in zip(order, order[1:]))] += 1
    return row


def insert(row):
    # Insert the new largest letter, preserving or adding one descent.
    out = [0] * (len(row) + 1)
    for k, value in enumerate(row):
        out[k] += (k + 1) * value
        out[k + 1] += (len(row) - k) * value
    return out


def check_laws(s):
    for n in range(4, len(s)):
        weights = (124 - 45*n, 45*n*n + 127*n - 654, -206*n*n + 227*n + 708,
                   303*n*n - 869*n + 458, -2*(71*n - 125)*(n - 2))
        assert sum(w*s[n-i] for i, w in enumerate(weights)) == 0
    for n in range(len(s) - 3):
        weights = (-2*(n+1)*(n+2)**3, 3*n**4 + 21*n**3 + 48*n*n + 40*n + 8,
                   -n*(n**3 + 9*n*n + 19*n + 12), n*(n+1)**2)
        assert sum(w*s[n+i] for i, w in enumerate(weights)) == 0


def check(limit=256):
    eulerian = [1]
    left, right = [], []
    for n in range(limit+1):
        if n < 8:
            assert eulerian == counts(n+1)
        row487 = [comb(n, k) + v - 1 for k, v in enumerate(eulerian)]
        row488 = [u + v - 1 for u, v in zip(eulerian, row487)]
        row489 = [u + v - 1 for u, v in zip(row487, row488)]
        left.append(sum(row488))
        right.append(sum(row489))
        assert left[-1] == 2*factorial(n+1) + 2**n - 2*(n+1)
        assert right[-1] == 3*factorial(n+1) + 2*2**n - 4*(n+1)
        eulerian = insert(eulerian)
    assert left[:11] == [1, 2, 10, 48, 246, 1460, 10130, 80752, 725998, 7258092, 79834602]
    assert right[:11] == [1, 2, 14, 72, 372, 2200, 15220, 121184, 1089116, 10887384, 119752404]
    check_laws(left)
    check_laws(right)
    print(f"Both prefixes, closed forms and both laws verified through row {limit}")


if __name__ == "__main__":
    check()
