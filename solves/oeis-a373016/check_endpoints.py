"""Compare direct next-square gaps to the two endpoint orbits, without floats."""

import sys
from math import isqrt
from pathlib import Path


def orbit(seed, limit):
    n, x = 0, seed
    while True:
        n, x = 7*n + 4*x + 2, 12*n + 7*x + 4
        if n > limit:
            return
        yield n


def main():
    table = {}
    if len(sys.argv) == 2:
        for line in Path(sys.argv[1]).read_text(encoding="utf-8").splitlines():
            if line.strip() and not line.lstrip().startswith("#"):
                i, gap = map(int, line.split())
                table[i] = gap
        if any(n not in table for n in range(1, 10_001)):
            raise ValueError("Incomplete A373016 reference table")

    limit = 1_000_000
    upper, lower = [], []
    for n in range(1, limit + 1):
        start = 3*n*n + 2*n
        gap = (isqrt(start) + 1)**2 - start
        bound = isqrt(12*n*n) + 3
        if not 1 <= gap <= bound or (n in table and table[n] != gap):
            raise ArithmeticError((n, gap, bound))
        if gap == bound:
            upper.append(n)
        if gap == 1:
            lower.append(n)

    if upper != list(orbit(0, limit)) or lower != list(orbit(1, limit)):
        raise ArithmeticError((upper, lower))
    print("Upper", upper)
    print("Lower", lower)
    if table:
        print("Matched the 10000 published gaps.")


if __name__ == "__main__":
    main()
