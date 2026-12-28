"""Recover and check the dual certificate, then verify the permutation of size 96."""

from collections import Counter
from itertools import accumulate

EXPECTED = [
    0, 2, 2, 3, 3, 5, 6, 6, 7, 7, 9, 9, 9, 11, 11,
    12, 12, 13, 15, 15, 16, 16, 18, 17, 2, 3, 3, 3, 3, 3,
    3, 3, 3, 3, 4, -11, -12, -10, -10, -9, -9, -7, -7, -7, -7,
    -7, -7, -6, -7, -5, -5, -4, -4, -3, -3, -3, -3, -3, -3, -3,
    -3, -3, -3, -3, -3, -3, -2, -2, -1, -1, 1, 0, 1, 1, 1,
    1, 1, 1, 3, 3, 4, 4, 6, 5, -10, -9, -9, -9, -9, -9,
    -9, -9, -9, -9, -8,
]


def divisor_sums(limit):
    result = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for m in range(d, limit + 1, d):
            result[m] += d
    return result


def potentials(n, cost):
    """Integer Hungarian algorithm. Index 0 is the auxiliary column."""
    u, v, owner, parent = ([0] * (n + 1) for _ in range(4))
    for row in range(1, n + 1):
        owner[0] = row
        seen = set()
        slack = [float("inf")] * (n + 1)
        j = 0
        while owner[j]:
            seen.add(j)
            i = owner[j]
            for k in range(1, n + 1):
                if k not in seen:
                    gap = cost[i + k] - u[i] - v[k]
                    if gap < slack[k]:
                        slack[k], parent[k] = gap, j
            delta, j = min((slack[k], k) for k in range(1, n + 1) if k not in seen)
            for k in range(n + 1):
                if k in seen:
                    u[owner[k]] += delta
                    v[k] -= delta
                else:
                    slack[k] -= delta
        while j:
            owner[j] = owner[parent[j]]
            j = parent[j]
    return [u[i] + v[i] for i in range(1, n + 1)]


def main():
    sigma = divisor_sums(192)
    cost = [3*(s - 1) - sigma[s] for s in range(193)]
    assert potentials(95, cost) == EXPECTED

    # These checks suffice regardless of how the weights were discovered.
    for i, a in enumerate(EXPECTED, 1):
        for j, b in enumerate(EXPECTED, 1):
            assert a + b <= 2 * cost[i + j]
    totals = list(accumulate(EXPECTED))
    assert min(totals[1:]) == 2 and min(totals[3:]) == 7

    pi = list(range(23, 0, -1)) + list(range(96, 23, -1))
    pi[2], pi[20] = 3, 21
    assert sorted(pi) == list(range(1, 97))
    args = Counter(i + x for i, x in enumerate(pi, 1))
    assert args == {6: 1, 24: 21, 42: 1, 120: 73}
    assert sum(q * sigma[s] for s, q in args.items()) == 3 * 96**2
    print("All 9025 inequalities and 94 positive prefixes checked.")
    print("Witness score", 3 * 96**2)


if __name__ == "__main__":
    main()
