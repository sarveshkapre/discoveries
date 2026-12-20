#!/usr/bin/env python3
"""Finite regression check only; Congruences.lean has no index bound."""

from itertools import combinations


def check(limit: int = 4096) -> None:
    powers = []
    p = 1
    while p <= limit + 2:
        powers.append(p)
        p *= 3
    distinct = {u + v for u, v in combinations(powers, 2)}
    single_or_double = set(powers) | {2 * p for p in powers}
    a = [0, 1]
    b = [1, 1]
    for n in range(2, limit + 1):
        s = sum(b[j] * a[n - j] for j in range(1, n)) % 3
        a.append(((4 * n * n - 1) * s) % 3)
        b.append((4 * n * s) % 3)
    for n in range(limit + 1):
        assert a[n] == int(n in powers), ("A396846", n)
        expected = 2 if n + 2 in distinct else int(n + 2 in single_or_double)
        assert b[n] == expected, ("A397245", n)
    print(f"Both residue classifications agree with the recurrence through n={limit}.")


if __name__ == "__main__":
    check()
