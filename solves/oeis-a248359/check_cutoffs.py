"""Certify all least cutoffs through 10,000 by rational interval arithmetic."""

from fractions import Fraction
from math import factorial
from pathlib import Path
import sys


def bounds(k):
    # 3.14159265358979323846 < pi < 3.14159265358979323847.
    # For k >= 4, 1 - cos(x) increases on this interval in x.
    # Truncate after terms of degree 8 and 10, respectively.
    a = 314159265358979323846
    b = 10**20 * k

    def deficit(p, terms):
        # One integer numerator over (2*terms)! b^(2*terms).
        scale = factorial(2 * terms)
        numerator = sum(
            (-1)**(i + 1) * (scale // factorial(2*i)) * p**(2*i) * b**(2*(terms-i))
            for i in range(1, terms+1)
        )
        return Fraction(numerator, scale * b**(2*terms))

    return deficit(a, 4), deficit(a + 1, 5)


def last_possible(deficit, k):
    # Largest integer n with n * k * deficit strictly below one.
    return (deficit.denominator - 1) // (k * deficit.numerator)


def main():
    table = {}
    if len(sys.argv) > 1:
        for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
            if line and line[0].isdigit():
                n, k = map(int, line.split())
                table[n] = k

    # k = 1, 2 and 3 fail even at n = 1 by their exact cosines.
    limit = 10_000
    values = []
    for k in range(4, 5*limit + 1):
        lower, upper = bounds(k)
        a = min(limit, last_possible(upper, k))
        b = min(limit, last_possible(lower, k))
        if a != b:
            raise ArithmeticError(f"ambiguous strict inequality for k={k}")
        values.extend([k] * max(0, a - len(values)))
        if len(values) == limit:
            break
    if len(values) != limit:
        raise ArithmeticError("incomplete range")
    if len(sys.argv) > 1:
        for n, k in enumerate(values, 1):
            if table[n] != k:
                raise ValueError(f"table disagrees at n={n}")
        print(f"Matched all {limit} supplied values.")
    jumps = [b - a for a, b in zip(values, values[1:])]
    if set(jumps) != {4, 5}:
        raise ArithmeticError("unexpected increment")
    print(f"Last cutoff {values[-1]}. Fours {jumps.count(4)}, fives {jumps.count(5)}.")


if __name__ == "__main__":
    main()
