"""Exclude multiplicity eight for supports in a given residue class, in characteristic zero."""
import argparse
import itertools
import math
from collections import Counter
from functools import lru_cache


def kernel_forms(pairs, prime):
    """Parametrize the kernel of the first r moment rows, using a unit minor."""
    powers = [(3 - j) * a + j * b for a, b in pairs for j in range(4)]
    rank = min(8, len({e % prime for e in powers}))
    rows = [[pow(e, k, prime) for e in powers] for k in range(rank)]
    pivots = []
    for col in range(12):
        i = len(pivots)
        if i == rank:
            break
        pivot = next((j for j in range(i, rank) if rows[j][col]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        inv = pow(rows[i][col], -1, prime)
        rows[i] = [(x * inv) % prime for x in rows[i]]
        for j, row in enumerate(rows):
            if j != i and row[col]:
                scale = row[col]
                rows[j] = [(x - scale * y) % prime for x, y in zip(row, rows[i])]
        pivots.append(col)
    assert len(pivots) == rank
    free = [j for j in range(12) if j not in pivots]
    forms = [[int(j == k) for k in free] for j in range(12)]
    for i, j in enumerate(pivots):
        forms[j] = [-rows[i][k] % prime for k in free]
    return forms


@lru_cache(None)
def monomials(variables, degree):
    return tuple(itertools.combinations_with_replacement(range(variables), degree))


def quadrics(forms, prime):
    variables = len(forms[0])
    basis = monomials(variables, 2)

    def product(a, b, j, k):
        return a[j] * b[k] + (a[k] * b[j] if j != k else 0)

    result = []
    for i in (0, 4, 8):
        a, b, c, d = forms[i:i + 4]
        for u, v, w, x, coeff in ((b, b, a, c, 3), (c, c, b, d, 3), (b, c, a, d, 9)):
            values = [(product(u, v, j, k) - coeff * product(w, x, j, k)) % prime
                      for j, k in basis]
            result.append(values)
    return result


@lru_cache(None)
def product_indices(variables, degree):
    columns = {term: i for i, term in enumerate(monomials(variables, degree))}
    return tuple(tuple(columns[tuple(sorted(mult + term))] for term in monomials(variables, 2))
                 for mult in monomials(variables, degree - 2))


def span_rank(relations, variables, degree, prime):
    size = len(monomials(variables, degree))
    echelon = {}
    for indices in product_indices(variables, degree):
        for rel in relations:
            row = [0] * size
            for j, entry in zip(indices, rel):
                row[j] = entry
            for j in range(size):
                if not row[j]:
                    continue
                if j not in echelon:
                    inverse = pow(row[j], -1, prime)
                    echelon[j] = [v * inverse % prime for v in row[j:]]
                    break
                coeff = row[j]
                row[j:] = [(v - coeff * w) % prime for v, w in zip(row[j:], echelon[j])]
            if len(echelon) == size:
                return size
    return len(echelon)


def certificate(pairs, prime, degrees):
    forms = kernel_forms(pairs, prime)
    rel = quadrics(forms, prime)
    variables = len(forms[0])
    for degree in degrees:
        size = len(monomials(variables, degree))
        if len(rel) * len(monomials(variables, degree - 2)) >= size:
            if span_rank(rel, variables, degree, prime) == size:
                return degree
    return 0


def normalized_forms(pairs, prime):
    for pair in pairs:
        for a, b in (pair, pair[::-1]):
            scale = pow((b - a) % prime, -1, prime)
            def normalize(x):
                return (x - a) * scale % prime
            yield tuple(sorted(tuple(sorted((normalize(s), normalize(t)))) for s, t in pairs))


def analyze(prime, degrees):
    if prime < 7 or any(prime % d == 0 for d in range(2, math.isqrt(prime) + 1)):
        raise ValueError("expected a prime >= 7")
    counts = Counter()
    cache = {}
    for a, b, c, d in itertools.combinations(range(2, prime), 4):
        for second, third in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))):
            pairs = ((0, 1), second, third)
            key = min(normalized_forms(pairs, prime))
            if key not in cache:
                cache[key] = certificate(key, prime, degrees)
            counts[cache[key]] += 1
    print(f"p={prime} anchored diagrams={sum(counts.values())} affine orbits={len(cache)}")
    for deg, count in sorted(counts.items()):
        print(f"  degree={deg or 'inconclusive'} anchored={count} orbits={list(cache.values()).count(deg)}")
    lone = next(((k, v) for k, v in cache.items() if v), None)
    if lone:
        key, degree = lone
        forms = kernel_forms(key, prime)
        variables = len(forms[0])
        print(f"  example={key}, moment rank={12 - variables}, degree={degree}, "
              f"certificate rank={len(monomials(variables, degree))}")
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("primes", type=int, nargs="+")
    parser.add_argument("--max-degree", type=int, default=4)
    args = parser.parse_args()
    degrees = range(2, args.max_degree + 1)
    for p in args.primes:
        # Two equal supports can cancel exactly with nonzero cube coefficients.
        assert not certificate(((0, 1), (0, 1), (2, 3)), p, degrees)
        analyze(p, degrees)
