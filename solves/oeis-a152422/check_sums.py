"""Compute the series from integer floors, without the fractional-part formulas."""

from decimal import Decimal, localcontext
from math import isqrt


def partial_sums(count, root):
    # u^n = a + b sqrt(3). Its integer part is a + isqrt(3 b^2).
    a, b = 1, 0
    scale = Decimal(1)
    z = (root - 1) / 2
    full = weighted = unweighted = Decimal(0)
    for n in range(1, count + 1):
        a, b = a + 3*b, a + b
        floor = a + isqrt(3*b*b)
        frac = Decimal(b)*root - (floor - a)
        if not 0 < frac < 1:
            raise ValueError(f"Insufficient precision at {n}")
        scale *= z
        full += frac * scale
        if n % 2:
            weighted += frac * scale
            unweighted += frac
    return full, weighted, unweighted


def check():
    with localcontext() as ctx:
        ctx.prec = 550
        root = Decimal(3).sqrt()
        targets = ((root - 1)/2, root/6, (3 + root)/3)
        for i, (s, target) in enumerate(zip(partial_sums(600, root), targets), 1):
            error = abs(s - target)
            if error >= Decimal("1e-80"):
                raise ValueError((i, error))
            print(f"C.{i}  absolute difference at cutoff 600  {error:.3E}")


if __name__ == "__main__":
    check()
