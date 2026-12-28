"""Finite tests of the repair and exact sufficient dimensions, standard library only."""

from fractions import Fraction
from math import isqrt


def test_repair(m: int) -> None:
    """A bit in mask S represents one monomial. A family is a mask of masks."""
    vertices = range(1 << m)
    inside = [sum(1 << b for b in vertices if b & s == b) for s in vertices]
    squares = [2 << s.bit_count() for s in vertices]
    required = [1] + [isqrt(n - 1) + 1 for n in squares[1:]]
    best = len(vertices)
    for family in range(1 << len(vertices)):
        fixed = family
        for v, square in zip(inside, squares):
            if (family & v).bit_count() ** 2 < square:
                fixed |= v
        assert all((fixed & v).bit_count() >= need for v, need in zip(inside, required))
        best = min(best, fixed.bit_count())
    print(f"m = {m}: checked {1 << len(vertices):,} repairs, minimum size {best}")


def sufficient_dimension(c: Fraction) -> int:
    """Solve C (25/28)^m < delta with a rational upper bound on C."""
    delta = min(c / 2, Fraction(1, 4))
    cost = 3 * 720 * (12 / delta**2) ** 6
    m = 0
    while cost >= delta:
        cost *= Fraction(25, 28)
        m += 1
    return m


if __name__ == "__main__":
    for dimension in range(5):
        test_repair(dimension)
    for d in (10, 100, 1000):
        gap = Fraction(1, d)
        print(f"Gap {gap} fails for every m >= {sufficient_dimension(gap)}")
