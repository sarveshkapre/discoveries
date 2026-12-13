"""Independent finite checks for both of Kurkov's A290615 formulas."""

from functools import cache
from math import factorial


@cache
def b(k):
    if k <= 1:
        return 1
    n = k // 2
    low = n & -n
    if k % 2:
        return b(n - low)
    return b(n) + b(2*n - low)


def gap_product(k):
    ones = k.bit_count()
    result = factorial((ones + 1) // 2)
    seen = 0
    for bit in bin(k)[2:]:
        if bit == "1":
            seen += 1
        else:
            result *= 1 + (seen + ones % 2) // 2
    return result


def maximal_triangular_rook_sets(n):
    total = 0

    def expand(i, used, unmatched_rows):
        nonlocal total
        if i == n:
            for x in unmatched_rows:
                if any(not (used >> y) & 1 for y in range(x,n)):
                    return
            total += 1
            return
        expand(i+1, used, unmatched_rows + [i])
        for y in range(i,n):
            if not (used >> y) & 1:
                expand(i+1, used | (1 << y), unmatched_rows)

    expand(0, 0, [])
    return total


for k in range(1 << 14):
    assert b(k) == gap_product(k), k
for n in range(1, 10):
    actual = maximal_triangular_rook_sets(n)
    predicted = sum(b(k) for k in range(1 << (n-1)))
    assert actual == predicted, (n, actual, predicted)
    print(n, actual)
for n in range(14):
    assert b((4**n-1)//3) == factorial((n+1)//2)**3, n
for n in range(70):
    assert gap_product((4**n-1)//3) == factorial((n+1)//2)**3, n
