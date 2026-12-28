"""Compare the product with literal forbidden-triple counts and Hardin's table."""

from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
from sys import argv


def direct(height, width):
    """Read columns downwards, then apply the two horizontal exclusions."""
    columns = ["".join(bits) for bits in product("01", repeat=height)]
    columns = [c for c in columns if "001" not in c and "101" not in c]
    yield len(columns)
    pairs = Counter(product(columns, repeat=2))
    yield sum(pairs.values())
    follow = {(a, b): [c for c in columns
                       if all(x+y+z not in ("000", "101") for x, y, z in zip(a, b, c))]
              for a, b in pairs}
    for _ in range(3, width+1):
        new = Counter()
        for (a, b), count in pairs.items():
            for c in follow[a, b]:
                new[b, c] += count
        pairs = new
        yield sum(pairs.values())


@lru_cache(None)
def padded(q, k):
    if k <= 2:
        return [1, q + 1, q + 1 + q*(q+1)//2][k]
    return padded(q, k-1) + q*padded(q, k-3)


def ways(q, k):
    if k < 3:
        return (q+1)**k
    return padded(q, k-1) + q*padded(q, k-2) + (q*(q+1)//2)*padded(q, k-3)


def count(h, k):
    return ways(1, k)*ways(h-1, k)


def check():
    for h in range(1, 11):
        for k, actual in enumerate(direct(h, 36), 1):
            assert actual == count(h, k), (h, k, actual)
    for h in range(1, 101):
        a = [count(h, k) for k in range(101)]
        q = h - 1
        for k in range(12, len(a)):
            assert a[k] == (a[k-1] + (4*h-3)*a[k-3] + q*(a[k-4]+a[k-5])
                            - q*q*(3*a[k-6]+2*a[k-7]) + q**3*a[k-9])
    print("360 direct column transfers and 8900 recurrence checks passed.")
    if len(argv) == 2:
        i, h, k = 0, 1, 1
        for line in Path(argv[1]).read_text().splitlines():
            if not line.strip() or line.startswith("#"):
                continue
            idx, value = map(int, line.split())
            i += 1
            assert idx == i and value == count(h, k), (i, h, k)
            h, k = (1, h+1) if k == 1 else (h+1, k-1)
        print(f"Verified {i} published entries.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    check()
