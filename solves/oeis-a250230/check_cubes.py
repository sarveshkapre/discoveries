"""Exhaust all arrays up to 20 and optionally check Hardin's full table."""

from itertools import product
from pathlib import Path
from sys import argv


def formula(n):
    return (9 * n**2 + 8 * n + 2 - 3 * (n % 2)) // 2


def check_words(limit):
    by_max = [0] * (limit + 1)
    signs = list(product((-1, 1), repeat=3))
    for word in product(range(limit + 1), repeat=4):
        a, b, c, d = word
        x, y, z = (b - a)**3, (c - b)**3, (d - c)**3
        if any(s*x + t*y + u*z == 0 for s, t, u in signs):
            by_max[max(word)] += 1
    total = 0
    for n, new in enumerate(by_max):
        total += new
        if total != formula(n):
            raise ValueError((n, total, formula(n)))
    print(f"All {(limit + 1)**4:,} arrays checked, including constant words.")


def check_table(path):
    data = [line.split() for line in Path(path).read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    if len(data) < 145:
        raise ValueError("Expected Hardin's first 145 rows")
    for n, (index, value) in enumerate(data, start=1):
        if (int(index), int(value)) != (n, formula(n)):
            raise ValueError((n, index, value))
    print(f"All {len(data)} table entries agree.")


if __name__ == "__main__":
    check_words(20)
    if len(argv) == 2:
        check_table(argv[1])
