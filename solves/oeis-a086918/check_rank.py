"""Rank A086918 without enumerating candidates. Only the tests use a scan."""
from functools import cache
from pathlib import Path
import sys

DIGITS = range(10)


def cap(n, k):
    """A bound above the largest n-digit filling is redundant."""
    return min(k, 10**n - 1)


@cache
def bridge(start, n, a, b, k):
    if n == 0:
        return int(not start or a != b)
    if n == 1:
        return sum((not start or x != a) and abs(a - x) == abs(x - b)
                   for x in range(k + 1))

    total = 0
    for x in DIGITS:
        delta = abs(a - x)
        if start and delta == 0:
            continue
        rest = k - 10**(n - 1) * x
        if rest < 0:
            break
        # Count the y=b possibility only once.
        for y in {b - delta, b + delta}:
            if y in DIGITS and y <= rest:
                total += bridge(False, n - 2, x, y, cap(n - 2, (rest - y) // 10))
    return total


@cache
def tail(n, a, k):
    if n == 0:
        return 1
    rest = k - 10**(n - 1) * a
    repeated = tail(n - 1, a, cap(n - 1, rest)) if rest >= 0 else 0
    return repeated + sum(bridge(True, n - 1, a, b, cap(n - 1, (k - b) // 10))
                          for b in DIGITS if b <= k)


def rank(k):
    return sum(tail(n, a, cap(n, k - a * 10**n))
               for n in range(2, len(str(k))) for a in range(1, 10)
               if a * 10**n <= k)


def direct(k):
    s = str(k)
    d = ''.join(str(abs(ord(x) - ord(y))) for x, y in zip(s, s[1:])).lstrip('0')
    return k >= 100 and d == d[::-1]


def check():
    count = 0
    for k in range(100001):
        count += direct(k)
        if k <= 6600 or k % 103 == 0 or k == 100000:
            assert rank(k) == count, (k, count)
    print("Direct scan through 100000,", count, "members")
    if len(sys.argv) == 2:
        rows = [tuple(map(int, s.split())) for s in Path(sys.argv[1]).read_text().splitlines()
                if s.strip() and not s.lstrip().startswith('#')]
        assert len(rows) == 1000
        for i, (j, k) in enumerate(rows, 1):
            assert i == j == rank(k) and direct(k), (i, j, k)
        print("Matched 1000 published ranks")
    k = int("123454321" * 4)
    assert direct(k) and rank(k) == rank(k - 1) + 1
    print(k, "has rank", rank(k))


if __name__ == "__main__":
    check()
