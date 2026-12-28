"""Compare all six relabelings with independent balanced ternary conversion."""

from itertools import permutations
from pathlib import Path
import sys


def test(n):
    digits = []
    m = n
    while m:
        m, d = divmod(m, 3)
        digits.append(d)

    least = n
    for p in permutations(range(3)):
        if digits and p[digits[-1]] == 0:
            continue
        value = 0
        for d in reversed(digits):
            value = 3 * value + p[d]
        least = min(least, value)

    width = 0
    m = n
    while m:
        m, d = divmod(m, 3)
        if d == 2:  # Replace 2 by −1 and carry one place.
            m += 1
        width += 1
    assert (n == least) == (width == len(digits))
    return least


def table(path):
    rows = Path(path).read_text().splitlines()
    pairs = [tuple(map(int, line.split())) for line in rows
             if line.strip() and not line.startswith("#")]
    assert all(i == j for i, (j, _) in enumerate(pairs))
    return [v for _, v in pairs]


if __name__ == "__main__":
    values = [test(n) for n in range(3 ** 10)]
    fixed = [n for n, v in enumerate(values) if v == n]
    print(f"Checked all {len(values)} inputs of at most ten ternary digits.")
    if len(sys.argv) == 3:
        assert table(sys.argv[1]) == values[:6561]
        assert table(sys.argv[2]) == fixed[:10001]
        print("Matched 6,561 orbit minima and 10,001 fixed points.")
