"""Verify strict interlacing of consecutive Eulerian-square rows using integers."""

import argparse
from fractions import Fraction


def row_polynomials(maximum):
    """Return the rows of A² with their common factor x removed, at x = -t."""
    eulerian = [[1]]  # Positive lengths start at A(1, 1) = 1.
    for n in range(2, maximum + 1):
        previous = [0, *eulerian[-1], 0]
        eulerian.append([
            (n - k + 1) * previous[k - 1] + k * previous[k]
            for k in range(1, n + 1)
        ])

    for n, outer in enumerate(eulerian, start=1):
        coefficients = [0] * n
        for weight, inner in zip(outer, eulerian):
            for j, coefficient in enumerate(inner):
                coefficients[j] += weight * coefficient
        yield [coefficient if j % 2 == 0 else -coefficient
               for j, coefficient in enumerate(coefficients)]


def sign_at(polynomial, point):
    """Evaluate the sign by Horner's rule after clearing the dyadic denominator."""
    numerator, denominator = point.numerator, point.denominator
    exponent = denominator.bit_length() - 1
    value = polynomial[-1]
    for index, coefficient in enumerate(reversed(polynomial[:-1]), start=1):
        value = value * numerator + (coefficient << (exponent * index))
    return (value > 0) - (value < 0)


def tighten(previous, current, left, right, before_sign):
    """Keep the old root bracket and obtain the new sign at both endpoints."""
    expected = -before_sign
    for _ in range(1024):
        if sign_at(current, left) == expected == sign_at(current, right):
            return left, right
        midpoint = (left + right) / 2
        sign = sign_at(previous, midpoint)
        if sign == before_sign:
            left = midpoint
        elif sign == expected:
            right = midpoint
        else:
            left, right = (left + midpoint) / 2, (midpoint + right) / 2
    raise ArithmeticError("Could not place an interlacing bracket with 1024 bisections")


def replay(maximum):
    previous = [1]
    brackets = []
    for n, current in enumerate(row_polynomials(maximum), start=1):
        if n == 1:
            continue

        refined = [tighten(previous, current, left, right, (-1) ** index)
                   for index, (left, right) in enumerate(brackets)]
        end = Fraction(1) + (refined[-1][1] if refined else 0)
        while sign_at(current, end) != (-1) ** (n - 1):
            end *= 2

        left_endpoints = [Fraction(0), *(right for _, right in refined)]
        right_endpoints = [*(left for left, _ in refined), end]
        brackets = list(zip(left_endpoints, right_endpoints))
        assert len(brackets) == len(current) - 1 == n - 1
        for index, (left, right) in enumerate(brackets):
            assert 0 <= left < right
            assert sign_at(current, left) == (-1) ** index
            assert sign_at(current, right) == (-1) ** (index + 1)
        previous = current

        if n % 10 == 0 or n == maximum:
            print(f"Through row {n}: {n - 1} strict interlacings verified", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("maximum", type=int, nargs="?", default=100)
    args = parser.parse_args()
    if args.maximum < 2:
        parser.error("maximum must be at least 2")
    replay(args.maximum)
