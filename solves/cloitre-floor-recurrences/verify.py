"""Check the floor equation and ordered Pell blocks with exact integer arithmetic."""

from fractions import Fraction
from math import isqrt


def floor_term(m, n):
    inner = isqrt(m * n * n)
    return m * n * n == n + isqrt(m * n * n * inner * inner)


def pell_term(m, n):
    x = m * n - 1
    for k in (m - 1, 2 * m - 1):
        y_squared, remainder = divmod(x * x + k, m)
        if remainder == 0 and isqrt(y_squared) ** 2 == y_squared:
            return True
    return False


def multiply(m, a, b):
    x, y = a
    u, v = b
    return x * u + m * y * v, x * v + y * u


def positive_value(m, x, y):
    if x >= 0 and y >= 0:
        return (x, y) != (0, 0)
    if x <= 0 and y <= 0:
        return False
    if x > 0:
        return x * x > m * y * y
    return m * y * y > x * x


def pell_unit(m):
    root = isqrt(m)
    offset, denominator, quotient = 0, 1, root
    x_previous, x = 1, quotient
    y_previous, y = 0, 1
    while x * x - m * y * y != 1:
        offset = denominator * quotient - offset
        denominator = (m - offset * offset) // denominator
        quotient = (root + offset) // denominator
        x_previous, x = x, quotient * x + x_previous
        y_previous, y = y, quotient * y + y_previous
    return multiply(m, (x, y), (x, y))


def determinant(p, q):
    return p[0] * q[1] - p[1] * q[0]


def first_band(m, u, v):
    band = []
    for n in range(1, u + 1):
        if floor_term(m, n):
            x, y = m * n - 1, isqrt(m * n * n)
            if positive_value(m, m * u - x, m * v - y):
                band.append((x, y))
    return band


def check_blocks(m, u, v):
    band = first_band(m, u, v)
    period = len(band)
    assert period > 0
    points = band[:]
    for _ in range(max(8, (m + 2) // period + 3)):
        points += [multiply(m, (u, v), p) for p in points[-period:]]
    terms = [(x + 1) // m for x, _ in points]
    assert all(a < b for a, b in zip(terms, terms[1:]))
    assert all(floor_term(m, n) for n in terms)
    assert [n for n in range(1, u + 1) if floor_term(m, n)] == [n for n in terms if n <= u]
    for order in (2, m):
        coefficients = []
        for k in range(len(terms) - order):
            p, q, r = points[k], points[k + order - 1], points[k + order]
            den = determinant(p, q)
            b = Fraction(determinant(p, r), den)
            c = Fraction(determinant(r, q), den)
            d = (1 - b - c) / m
            assert c != 0
            assert terms[k + order] == b * terms[k + order - 1] + c * terms[k] + d
            if k < period:
                coefficients.append((b, c, d))
            else:
                assert coefficients[k % period] == (b, c, d)
    return 2 * len(terms) - 2 - m


if __name__ == "__main__":
    checks, parameters, recurrence_checks = 0, 0, 0
    for m in range(2, 151):
        if isqrt(m) ** 2 == m:
            continue
        for n in range(1, 5001):
            assert floor_term(m, n) == pell_term(m, n), (m, n)
            checks += 1
        u, v = pell_unit(m)
        if u <= 20_000:
            recurrence_checks += check_blocks(m, u, v)
            parameters += 1
    print(f"{checks:,} exact classifications agreed.")
    print(f"{recurrence_checks:,} recurrence steps from the first band checked across {parameters} parameters.")
