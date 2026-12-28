"""Greedy expansion, direct re-parsing of runs, and optional table checks."""
from itertools import groupby
from pathlib import Path
import sys


def generate(n):
    # Work in the original A281579 convention. For a block of a[i]-1
    # differences choose the smallest new slope leaving every term >= 2.
    a = [2]
    prev = None
    i = 0
    while len(a) < n:
        length = a[i] - 1
        d = -((a[-1] - 2) // length)
        if d == prev:
            d += 1
        start = a[-1]
        a.extend(start + k*d for k in range(1, length + 1))
        prev = d
        i += 1
    return a


def main():
    a = generate(1_000_000)
    assert min(a) == 2
    differences = (v - u for u, v in zip(a, a[1:]))
    total = 0
    for i, (_, run) in enumerate(groupby(differences)):
        length = sum(1 for _ in run)
        assert length + 1 == a[i]
        total += length
    assert total + 1 == len(a)
    longest = count = 0
    for value, run in groupby(a):
        length = sum(1 for _ in run)
        if value == 2:
            longest = max(length, longest)
            count += 1
    print(len(a), "terms through a complete arithmetic run")
    print(count, "blocks of twos, longest observed length", longest)
    for shift, filename in enumerate(sys.argv[1:]):
        rows = [tuple(map(int, s.split())) for s in Path(filename).read_text().splitlines()
                if s.strip() and not s.lstrip().startswith('#')]
        assert len(rows) == 10_000
        assert all(i == j and a[i-1] - shift == x for i, (j, x) in enumerate(rows, 1))
        print("Matched 10000 terms at shift", shift)


if __name__ == "__main__":
    main()
