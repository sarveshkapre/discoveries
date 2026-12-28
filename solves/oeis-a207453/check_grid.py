"""Check the original forbidden triples, polynomial coefficients and optional OEIS file."""

import sys
from itertools import product
from math import comb, isqrt
from pathlib import Path

# Coefficients of h, h^2, ... from the fifteen column conjectures in A207453.
COLUMNS = (
    (2,),
    (0, 4),
    (-6, 12),
    (-10, 10, 10),
    (0, -32, 48),
    (26, -104, 78, 26),
    (42, -84, -84, 168),
    (0, 204, -612, 408, 68),
    (-110, 660, -990, 0, 550),
    (-178, 534, 534, -2670, 1780, 178),
    (0, -1152, 5184, -6912, 1440, 1728),
    (466, -3728, 8388, -2796, -9320, 6990, 466),
    (754, -3016, -3016, 27144, -36946, 10556, 5278),
    (0, 6100, -36600, 73200, -42700, -25620, 25620, 1220),
    (-1974, 19740, -59220, 39480, 98700, -165816, 55272, 15792),
)


def independent_sets(k, q):
    """Choose r mutually nonadjacent positions among the first k-1."""
    return sum(comb(k - r, r) * q**r for r in range(k // 2 + 1))


def formula(h, k):
    return 2 * h * independent_sets(k, 1) * independent_sets(k, h - 1)


def coefficients(k):
    """Expand (h-1)^r by the binomial theorem over the integers."""
    scale = 2 * independent_sets(k, 1)
    out = [0] * (k // 2 + 1)
    for r in range(len(out)):
        for j in range(r + 1):
            out[j] += scale * comb(k - r, r) * comb(r, j) * (-1)**(r - j)
    return tuple(out)


def brute(h, k):
    count = 0
    for bits in product("01", repeat=h * k):
        grid = "".join(bits)
        rows = (grid[i:i+k] for i in range(0, h * k, k))
        if any("000" in row or "001" in row for row in rows):
            continue
        cols = (grid[i::k] for i in range(k))
        if not any("001" in col or "101" in col for col in cols):
            count += 1
    return count


def check_table(path):
    position = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        i, observed = map(int, line.split())
        position += 1
        d = (isqrt(8 * (i - 1) + 1) - 1) // 2
        h = i - d * (d + 1) // 2
        k = d + 2 - h
        if i != position or formula(h, k) != observed:
            raise ArithmeticError((i, h, k, observed))
    if position < 1573:
        raise ValueError("Incomplete A207453 table")
    print(f"Matched {position} antidiagonal entries.")


def main():
    for k, expected in enumerate(COLUMNS, start=1):
        if coefficients(k) != expected:
            raise ArithmeticError((k, coefficients(k), expected))
    shapes = [(h, k) for h in range(1, 6) for k in range(1, 6) if h * k <= 16]
    for h, k in shapes:
        if brute(h, k) != formula(h, k):
            raise ArithmeticError((h, k))
    print(f"Matched all {len(COLUMNS)} column polynomials and {len(shapes)} direct counts.")
    if len(sys.argv) == 2:
        check_table(Path(sys.argv[1]))


if __name__ == "__main__":
    main()
