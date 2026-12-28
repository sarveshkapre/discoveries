"""Cross-check by storing the last three letters, without using any block structure."""

from collections import Counter
from math import comb


def counts(m, max_length):
    """A zero in a missing predecessor position constrains no positive letter."""
    states = Counter({(0, 0, 0): 1})
    yield 1
    for _ in range(max_length):
        following = Counter()
        for (a, b, c), multiplicity in states.items():
            for x in range(max(a, b) + 1, m + 1):
                following[b, c, x] += multiplicity
        states = following
        yield sum(states.values())


def formula(n, m):
    return sum(comb(k, n - k) * comb(m + n - k, n) for k in range(n + 1))


def main():
    # The original entry has offset 1. Include the empty word as a boundary check.
    diagonal = (1, 1, 4, 9, 31, 88, 288, 889, 2884, 9211, 29976, 97296,
                318371, 1042756, 3429604, 11298969, 37320679, 123473176)
    checked = 0
    for m, expected in enumerate(diagonal):
        for n, observed in enumerate(counts(m, 36)):
            if observed != formula(n, m) or (n == m and observed != expected):
                raise ArithmeticError((n, m, observed, formula(n, m)))
            checked += 1
    print(f"Matched {checked} cases, including all {len(diagonal) - 1} published values.")


if __name__ == "__main__":
    main()
