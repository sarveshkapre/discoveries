"""Exact rational checks for the constructions in LINEAR.md. Standard library only."""
from fractions import Fraction
from collections import defaultdict
from functools import cache
from itertools import combinations, product
from math import prod


def lagrange(nodes, j, t):
    return prod(Fraction(t - x, nodes[j] - x)
                for i, x in enumerate(nodes) if i != j)


def evaluation_construction(n):
    targets = list(range(n))
    copies = (n + 1) // 2
    nodes = targets * copies + [n] * (n // 2)
    first = [[lagrange(targets, a, t) for a in targets] for t in nodes]
    checked = 0
    for b in targets:
        # Store both trailing factors. Each term is assigned one diagonal slot.
        slot = [None] * len(nodes)
        for copy in range(copies):
            slot[copy*n + b] = (copy, Fraction(1))
        others = [x for x in range(n + 1) if x != b]
        for copy in range(n // 2):
            for j, t in enumerate(others):
                u = copy*n + t if t < n else copies*n + copy
                slot[u] = (copies + copy, lagrange(others, j, b))
        for a, c, d in product(targets, repeat=3):
            value = sum(first[u][a] * pair[1] for u, pair in enumerate(slot)
                        if pair is not None and c == pair[0] and d == pair[0])
            assert value == int(a == b and c == d)
            checked += 1
    # Independent integer optimization of the two necessary inequalities.
    best = min(max(n*n - (n-1)*m, n + (n-1)*m) for m in range(n+1))
    assert best == len(nodes)
    return len(nodes), checked


def linear_rank(rows):
    basis = {}
    for row in rows:
        row = [Fraction(x) for x in row]
        for j in sorted(basis):
            coefficient = row[j]
            row = [x - coefficient*y for x, y in zip(row, basis[j])]
        j = next((i for i, x in enumerate(row) if x), None)
        if j is not None:
            pivot = row[j]
            basis[j] = [x / pivot for x in row]
    return len(basis)


def largest_layer(vectors, score):
    by_score = defaultdict(list)
    for v in vectors:
        by_score[score(v)].append(v)
    return max(by_score.values(), key=len)


@cache
def interpolation_coefficients(size, node):
    coefficients = [Fraction(1)]
    for j in range(size):
        if j == node:
            continue
        old = coefficients
        coefficients = [Fraction(0)] * (len(old) + 1)
        for k, value in enumerate(old):
            coefficients[k] -= j * value / (node - j)
            coefficients[k + 1] += value / (node - j)
    return coefficients


def sphere_construction(s, dimension, n):
    cube = list(product(range(s), repeat=dimension))
    symbols = largest_layer(cube, lambda a: sum(z*z for z in a))[:n]
    assert len(symbols) == n
    side = 2*s - 1
    samples = list(product(range(side), repeat=dimension))

    @cache
    def monomial(a):
        return [prod(z**k for z, k in zip(node, a)) for node in samples]

    @cache
    def decoder(exponents):
        return [prod(interpolation_coefficients(side, z)[k]
                     for z, k in zip(node, exponents)) for node in samples]

    for b in symbols:
        tails = largest_layer(cube, lambda u: sum(x*y for x, y in zip(b, u)))[:n]
        assert len(tails) == n
        for a, t, u in product(symbols, tails, tails):
            target = tuple(x+y for x, y in zip(b, u))
            value = sum(x*y*w for x, y, w in zip(monomial(a), monomial(t), decoder(target)))
            assert value == int(a == b and t == u)
    return len(samples), n**4


def overlapping_example():
    # The first two rows are fifth finite differences at 0 and 1. The last
    # row takes the quadratic coefficient of a quartic by interpolation.
    z0 = [-1, 5, -10, 10, -5, 1, 0]
    z1 = [0, -1, 5, -10, 10, -5, 1]
    z2 = [Fraction(x, 24) for x in [35, -104, 114, -56, 11, 0, 0]]
    rows = [z0, z1, z2]
    nodes = range(7)
    for a, c, d in product(range(3), repeat=3):
        value = sum(rows[a][t] * t**c * t**(2-d) for t in nodes)
        assert value == int(a == 2 and c == d)
    dictionary = list(zip(*rows))
    e = [0, 0, 1]
    recovery = []
    for size in range(1, 8):
        for indexes in combinations(nodes, size):
            vectors = [dictionary[i] for i in indexes]
            if linear_rank(vectors) == linear_rank([*vectors, e]):
                recovery.append(set(indexes))
    assert min(map(len, recovery)) == 3
    assert any(x.isdisjoint(y) for x, y in combinations(recovery, 2))
    assert not any(x.isdisjoint(y) and x.isdisjoint(z) and y.isdisjoint(z)
                   for x, y, z in combinations(recovery, 3))
    return len(recovery)


if __name__ == "__main__":
    for size in range(2, 9):
        width, entries = evaluation_construction(size)
        print(f"n={size}: width {width}, {entries} rational tensor entries agree")
    print(f"One-target n=3: 27 entries, 127 subsets, {overlapping_example()} "
          "recovering subsets, maximum disjoint count 2")
    for s, d, n in [(2, 3, 3), (2, 4, 6), (3, 2, 2)]:
        width, entries = sphere_construction(s, d, n)
        print(f"Sphere s={s}, d={d}, n={n}: {width} terms, {entries} actual rational sums agree")
