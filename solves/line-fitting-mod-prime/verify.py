"""Exact checks of integer and rational grid-line agreement."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def is_prime(p):
    return p > 1 and all(p % q for q in range(2, isqrt(p) + 1))


def modular_agreement(weights, p):
    n = len(weights) - 1
    return max(sum(weights[x][r] for x in range(n + 1)
                   if (r := (a * x + b) % p) <= n)
               for a, b in product(range(p), repeat=2))


def rational_agreement(weights):
    n = len(weights) - 1
    support = [(x, y) for x, y in product(range(n + 1), repeat=2)
               if weights[x][y]]
    lines = {(Fraction(0), Fraction(y)) for _, y in support}
    for (x, y), (xx, yy) in combinations(support, 2):
        if xx != x:
            slope = Fraction(yy - y, xx - x)
            lines.add((slope, y - slope * x))
    return max(sum(weights[x][y] for x, y in support if a * x + b == y)
               for a, b in lines)


def integer_agreement(weights):
    n = len(weights) - 1
    return max(sum(weights[x][y] for x in range(n + 1)
                   if 0 <= (y := a * x + b) <= n)
               for a, b in product(range(n + 1), repeat=2))


if __name__ == "__main__":
    witness = [[0, 1, 0], [0, 0, 0], [0, 0, 1]]
    assert integer_agreement(witness) == 1
    for p in (p for p in range(3, 128) if is_prime(p)):
        assert modular_agreement(witness, p) == 2
    for n in range(1, 10):
        p = next(p for p in range(n * n + 1, 2 * n * n + 10) if is_prime(p))
        decreasing = [[int(x + y == n) for y in range(n + 1)]
                      for x in range(n + 1)]
        assert integer_agreement(decreasing) == 1
        assert modular_agreement(decreasing, p) == n + 1
        for seed in range(6):
            weights = [[(13 * x * x + 17 * y * y + 5 * x * y + seed * (7 + x + y)) % 23
                        for y in range(n + 1)] for x in range(n + 1)]
            assert rational_agreement(weights) == modular_agreement(weights, p)
    print("Checked the two-point witness at every odd prime below 128.")
    print("Checked the exact nonnegative-coefficient witnesses and 54 weighted rational cases.")
