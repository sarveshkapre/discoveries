"""Generate deficit partitions and check the proposed ranges of OEIS A226912."""
from math import isqrt
from pathlib import Path
import sys


def parts(d, bound):
    if d == 0:
        yield ()
    for s in range(2, min(bound, isqrt(d + 1)) + 1):
        for tail in parts(d - s*s + 1, s):
            yield (s,) + tail


def place(width, sides):
    """Build an explicit packing and detect collisions using occupied unit cells."""
    used = set()
    x = y = height = 0
    for s in sides:
        if x + s > width:
            y += height
            height = x = 0
        height = max(height, s)
        assert x + s <= width and y + s <= width
        block = {(x + i, y + j) for i in range(s) for j in range(s)}
        assert used.isdisjoint(block)
        used.update(block)
        x += s
    return width**2 - len(used) + len(sides)


def read_table(path):
    entries = {}
    for line in Path(path).read_text().splitlines():
        if line.strip() and not line.lstrip().startswith("#"):
            i, v = map(int, line.split())
            entries[i] = v
    def get(n, k):
        return entries[(n - 1)*n*(2*n - 1)//6 + k]
    return get


if __name__ == "__main__":
    table = read_table(sys.argv[1]) if len(sys.argv) == 2 else None
    tests = 0
    for n in range(7, 14):
        start = n*n//2 + 3
        for k in range(start, n*n + 1):
            d = n*n - k
            count = 0
            for xs in parts(d, isqrt(d + 1)):
                assert place(n - 1, xs) == k + 1 - 2*n
                assert place(n, xs) == k
                count += 1
            if table:
                assert count == table(n, k) == table(n - 1, k + 1 - 2*n)
            tests += 1
        if table:
            assert table(n, start - 1) > table(n - 1, start - 2*n)
    print(f"Checked {tests} tail entries by enumerating all deficit partitions.")
    if table:
        print("Supplied table agrees, including all seven strict boundaries.")
