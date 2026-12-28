"""Generate Quet's sequence directly, checking integer bounds on the way."""

from bisect import bisect_right
from math import isqrt
from pathlib import Path
import sys


def check(limit):
    a = [0, 1]
    for n in range(1, limit + 1):
        p = bisect_right(a, n) - 1
        v = a[p]
        deficit = n * n - 2 * a[n]
        assert deficit == v * v - 2 * a[v] + (n - v) ** 2
        if n >= 2:
            assert deficit >= 0 and deficit ** 2 <= 49 * n ** 3
        # Enclose sqrt(2n) between consecutive integers. Use a lower bound
        # for the fourth root on the right. No floating-point comparisons.
        error = abs(3 * deficit - 2 * n * isqrt(2 * n)) + 2 * n
        assert error <= 450 * n * isqrt(isqrt(n))
        a.append(a[n] + v)
    return a


def main():
    values = check(100_000)
    assert values[1:11] == [1, 2, 4, 6, 10, 14, 20, 26, 32, 38]
    print("Checked exact plateau identities and error bounds through n = 100000.")
    if len(sys.argv) == 2:
        rows = Path(sys.argv[1]).read_text().splitlines()
        pairs = [tuple(map(int, line.split())) for line in rows
                 if line.strip() and not line.startswith("#")]
        assert pairs == list(enumerate(values[1:10_001], 1))
        print("Matched all 10,000 published terms.")


if __name__ == "__main__":
    main()
