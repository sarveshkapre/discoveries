"""Compute exact polynomial constituents and witnesses for the minimal quasiperiod."""

from fractions import Fraction

from affine_candidates import sixth_rows
from check_affine_cover import canonical_rows, read_data


def multiply_affine(poly, slope, offset):
    """Increase degree by at most one, with coefficients in ascending order."""
    result = [Fraction(0)] * (len(poly) + 1)
    for i, coefficient in enumerate(poly):
        result[i] += coefficient * offset
        result[i + 1] += coefficient * slope
    return result


def constituent(r, rows):
    values = [[Fraction(1)]]
    for row in rows:
        coefficients = [Fraction(0)] * (len(values) + 1)
        for weight, (slope_n, constant_n) in zip(values, row, strict=True):
            slope = Fraction(slope_n, 300)
            offset = constant_n - r * slope
            for i, term in enumerate(multiply_affine(weight, slope, offset)):
                coefficients[i] += term
        values.append(coefficients)
    return tuple(values[-1])


def evaluate(coefficients, h):
    result = Fraction(0)
    for coefficient in reversed(coefficients):
        result = result * h + coefficient
    return result
