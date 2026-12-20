"""Reconstruct the finite classification from LCMs with integer arithmetic only."""
from fractions import Fraction
from math import lcm

# The first prime past 127 is 131. All later first values are smaller.
PRIMES = [p for p in range(2, 132) if all(p % i for i in range(2, p))]


def classify(n):
    inside, outside = [], []
    for p in PRIMES:
        j = 1
        while n % p**j == 0:
            inside.append((p, j))
            j += 1
        outside.append((p, j))

    # Search for either a separating exponent or a reversed pair.
    for t in range(1, 33):
        for r in range(1, t + 1):
            def margin(pair):
                p, j = pair
                return (j + 1)**t - j**t * p**r

            lower = min(inside, key=margin)
            upper = max(outside, key=margin)
            if margin(lower) > 0 > margin(upper):
                return True
            if margin(lower) < 0 < margin(upper):
                return False
    raise ArithmeticError(f"No strict certificate found for {n}")


def score(n):
    return sum(Fraction(1, d**10) for d in range(1, n+1) if n % d == 0)


def main():
    solutions = {1}
    passed = [1]
    for m in range(2, 128):
        n = lcm(*range(1, m+1))
        if classify(n):
            passed.append(m)
            solutions.add(n)
    assert passed == [1, 2, 3, 4, 5, 6, 9, 10, 16]
    assert sorted(solutions) == [1, 2, 6, 12, 60, 2520, 720720]
    # Direct divisor sums at the three arguments, without the product formula.
    assert (score(120) / score(60))**3 < score(840) / score(120)
    print("Passing indices through 127", passed)
    print("Distinct LCMs", sorted(solutions))
    print("Direct comparison at k = -10 passed")


if __name__ == "__main__":
    main()
