"""Independent incremental factorization of k! and exact threshold checks."""

from fractions import Fraction
from math import factorial, isqrt


def thresholds(limit):
    """Return the first k >= 1 with sigma(k!) >= n k! for n from 0 through 16."""
    least_factor = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least_factor[p] == p:
            for j in range(p * p, limit + 1, p):
                if least_factor[j] == j:
                    least_factor[j] = p
    series = {}
    sigma = 1
    fact = 1
    result = []
    for k in range(1, limit + 1):
        fact *= k
        x = k
        while x > 1:
            p = least_factor[x]
            old = series.get(p, 1)
            # Adding one p turns 1 + ... + p^v into 1 + p (1 + ... + p^v).
            series[p] = 1 + p * old
            quotient, remainder = divmod(sigma, old)
            assert remainder == 0
            sigma = quotient * series[p]
            x //= p
        while len(result) * fact <= sigma:
            result.append(k)
        if len(result) >= 17:
            return result[:17]
    raise ValueError("raise the search limit")


if __name__ == "__main__":
    h = sum(Fraction(1, i) for i in range(1, 101))
    assert sum(h**i / factorial(i) for i in range(17)) > 101 * Fraction(177, 100)
    a = thresholds(8100)
    assert a == [1, 1, 3, 5, 9, 14, 23, 43, 79, 149, 263, 461, 823,
                 1451, 2549, 4483, 7879]
    assert all(a[n + 1] < 2 * a[n] for n in range(2, 16))
    print("n = 0 through 16:", a)
    print("Smallest strict margin:", min(2 * a[i] - a[i + 1] for i in range(2, 16)))
