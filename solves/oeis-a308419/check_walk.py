"""Simulate the two choices as stated. No estimates of collision times are used."""

from itertools import count
from pathlib import Path
from sys import argv


def stop(x, cap=100_000):
    seen = {x}
    for k in count(1):
        if k > cap:
            raise RuntimeError(f"Step cap {cap} exceeded")
        if x > k and x - k not in seen:
            x -= k
        elif x + k not in seen:
            x += k
        else:
            return k
        seen.add(x)


def check(start, expected):
    got = stop(start)
    if got != expected:
        raise ValueError((start, got, expected))


def verify():
    initial = [24, 24, 13, 21, 3, 3, 3, 15, 6, 6, 6, 15, 12, 9, 9, 9]
    for n, expected in enumerate(initial):
        check(n, expected)
    for m in range(4, 1001):
        base = m * (m + 1) // 2
        if m >= 13:
            check(base + 1, m + 6)
        for r in (m - 1, m, m + 1):
            check(base + r, 3*m - 3)
    print("A308419 prefix and 3,979 short and long starts through m=1000 passed.")


def compare(path):
    lines = [s.split() for s in Path(path).read_text().splitlines()
             if s.strip() and not s.lstrip().startswith("#")]
    if len(lines) < 10_001:
        raise ValueError("Expected indices 0 through 10000 of A334219")
    for i, (index, value) in enumerate(lines):
        if i != int(index):
            raise ValueError("Table has a gap")
        check(i + 1, int(value))
    print(f"A334219: all {len(lines)} rows match the start at index + 1.")


if __name__ == "__main__":
    verify()
    if len(argv) == 2:
        compare(argv[1])
