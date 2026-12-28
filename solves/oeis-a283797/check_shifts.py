"""Exact enumeration by residue classes, checked against literal rotations."""

from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb, gcd


def possible(n: int, q: int, k: int) -> bool:
    return k % gcd(n, q) == 0 and k % gcd(n, q + 1) == 0


def fixed(n: int, q: int, k: int) -> int:
    """Number of admissible first rows, with period allowed to divide n."""
    if not possible(n, q, k):
        return 0
    d, e = gcd(n, q), gcd(n, q + 1)
    marked = n // (d * e)
    target = k // e
    # Each of d residue classes supplies k/d ones. Track marked positions.
    factor = [comb(marked, j) * comb(n // d - marked, k // d - j)
              for j in range(min(marked, k // d, target) + 1)]
    poly = [1]
    for _ in range(d):
        poly = [sum(coef * poly[s - j] for j, coef in enumerate(factor)
                    if 0 <= s - j < len(poly)) for s in range(target + 1)]
    return poly[target]


@lru_cache(maxsize=None)
def primitive(n: int, q: int, k: int) -> int:
    """Subtract words with each proper least period."""
    count = fixed(n, q, k)
    for r in range(2, gcd(n, k) + 1):
        if n % r == k % r == 0:
            count -= primitive(n // r, q % (n // r), k // r)
    assert count >= 0
    return count


def entry(n: int, k: int) -> int:
    if not n:
        return int(k == 0)
    return sum(primitive(n // r, q, k // r) for r in range(1, gcd(n, k) + 1)
               if n % r == k % r == 0 for q in range(n // r))


def literal(n: int) -> list[int]:
    """Construct every matrix and deduplicate for each distinct first row."""
    counts = [0] * (n + 1)
    with_shift = [[0] * (n + 1) for _ in range(n)]
    for row in product((0, 1), repeat=n):
        k = sum(row)
        rotations = [row[j:] + row[:j] for j in range(n)]
        seen = set()
        for q in range(n):
            matrix = tuple(rotations[i * q % n] for i in range(n))
            valid = (sum(matrix[i][i] for i in range(n)) == k
                     and all(sum(col) == k for col in zip(*matrix)))
            if row == (1,) * k + (0,) * (n - k):
                assert valid == possible(n, q, k)
            if valid:
                with_shift[q][k] += 1
                seen.add(matrix)
        counts[k] += len(seen)
    for q in range(n):
        assert with_shift[q] == [fixed(n, q, k) for k in range(n + 1)]
    return counts


if __name__ == "__main__":
    values = [entry(0, 0)]
    for size in range(1, 14):
        result = [entry(size, k) for k in range(size + 1)]
        assert result == literal(size)
        values.extend(result)
    # Digest of the comma-separated entries in the OEIS example rows 0 to 13.
    assert sha256(",".join(map(str, values)).encode()).hexdigest() == (
        "71cb4ca0ce00fbee4aae2298c3f90464fd5edb4b94bed47ada3b53743714563e"
    )
    print(f"All fixed shifts, distinct counts and {len(values)} OEIS entries matched.")
