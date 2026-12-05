from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod


def weight(e, support):
    return prod(abs(e - d) for d in support if e != d)


prefix = {
    sum(terms)
    for row in ((0, 1, 5), (3, 7, 8))
    for terms in product(row, repeat=3)
}
assert len(prefix) == 20 and max(prefix) == 24
lo, mid, hi = (weight(e, prefix) for e in (0, 5, 10))
ratio = Fraction(3 * mid**2, lo * hi)
assert ratio == Fraction(10_584_064, 220_505_439)
assert ratio * Fraction(484, 459)**10 < Fraction(1, 10)

exponents = (0, 9, 210, 78, 255, 256, 103, 188, 193)
signs = (1, -1, 1, -1, -1, 1, 1, -1, 1)
groups = defaultdict(Counter)
for start in (0, 3, 6):
    for indices in product(range(start, start + 3), repeat=3):
        power = sum(exponents[i] for i in indices)
        counts = tuple(indices.count(i) for i in range(9))
        groups[power][counts] += 1
support = sorted(groups)
assert len(support) == 30

vectors, base_heights, phases, cubes = {}, {}, {}, {}
coefficient_signs = []
for rank, e in enumerate(support):
    (counts, multinomial), = groups[e].items()
    sign = prod(s**count for s, count in zip(signs, counts))
    coefficient_signs.append(sign)
    vectors[e] = counts
    base_heights[e] = multinomial * weight(e, support)
    phases[e] = sign * (-1)**(len(support) - 1 - rank)
    cubes[e] = next(i for i, count in enumerate(counts) if count) // 3
assert sum(a != b for a, b in zip(coefficient_signs, coefficient_signs[1:])) == 28


def inequality(a, b, c):
    assert a < b < c and phases[a] == phases[b] == phases[c]
    divisor = gcd(b - a, c - b)
    p, q = (b - a) // divisor, (c - b) // divisor
    direction = tuple(
        (p + q) * middle - q * low - p * high
        for low, middle, high in zip(vectors[a], vectors[b], vectors[c])
    )
    bound = Fraction(base_heights[a]**q * base_heights[c]**p,
                     base_heights[b]**(p + q))
    return direction, bound


magnitudes = (Fraction(1), Fraction(4, 3)) + (Fraction(1),) * 7
checks = 0
for cube in range(3):
    for a, b, c in combinations((e for e in support if cubes[e] == cube), 3):
        if phases[a] == phases[b] == phases[c]:
            direction, bound = inequality(a, b, c)
            assert prod(m**r for m, r in zip(magnitudes, direction)) >= bound
            checks += 1
assert checks == 108

rows = [inequality(*points) for points in
        ((420, 588, 765), (0, 210, 234), (420, 630, 765))]
multipliers = (21, 23, 31)
assert all(sum(k * r[i] for k, (r, _) in zip(multipliers, rows)) == 0
           for i in range(9))
assert prod(bound**k for k, (_, bound) in zip(multipliers, rows)) > 1
print("Separated-family bound, 108 same-cube checks, and cross-cube contradiction passed.")
