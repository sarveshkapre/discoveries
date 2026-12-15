"""Direct checks of the two-layer certificate, the prime range, and the
orbit used to fix the added color-zero edge. No solver is required."""
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

def distance(a, b, p):
    return min((a - b) % p, (b - a) % p)

def layer(witness):
    p = 13
    data = json.loads(witness.read_text())['pair_witnesses']
    pairs = set(combinations(range(6), 2))
    assert set(data) == {f'{a},{b}' for a, b in pairs}
    for a, b in pairs:
        s = data[f'{a},{b}']
        assert len(s) == len(set(s)) == 6 and set(s) <= set(range(p))
        distances = {distance(i, j, p) - 1 for i, j in combinations(s, 2)}
        assert len(distances) == 5 and {a, b} <= distances
    def shift(v, j):
        return v // p * p + (v + j) % p
    def orbit(x, y):
        return frozenset(tuple(sorted((shift(x, j), shift(y, j)))) for j in range(p))
    orbits = {orbit(x, y) for x, y in combinations(range(2*p), 2)}
    assert len(orbits) == 25 and all(len(o) == 13 for o in orbits)
    print('Two layers of 13:', len(orbits), 'orbits and', len(pairs), 'verified distance pairs')

def primes():
    tested = checks = 0
    for r in range(2, 19):
        for p in range(2*r+1, (r+1)**2):
            if any(p % x == 0 for x in range(2, isqrt(p)+1)):
                continue
            if p == 2*r+1:
                assert all({(d*x) % p for x in range(p)} == set(range(p))
                           for d in range(1, r+1))
                continue
            pairs = set()
            for d in range(1, (p+1)//2):
                distances = sorted({distance(x*d, 0, p) for x in range(1, r+1)})
                assert len(distances) == r
                pairs.update(combinations(distances, 2))
            assert pairs == set(combinations(range(1, (p+1)//2), 2))
            checks += len(pairs)
            tested += 1
    print('Prime layers, r = 2 to 18:', tested, 'parameter pairs and', checks, 'forced distinctions')

def rescue():
    points = list(range(25))
    x = lambda a: a // 5
    y = lambda a: a % 5
    nonzero = {(u, v) for u, v in combinations(points, 2)
               if x(u) != x(v) and y(u) != y(v)}
    assert len(nonzero) == 200
    for u, v in sorted(nonzero):
        dx, dy = (x(v)-x(u)) % 5, (y(v)-y(u)) % 5
        def norm(a):
            return 5*((x(a)-x(u))*pow(dx, -1, 5) % 5) + (y(a)-y(u))*pow(dy, -1, 5) % 5
        assert (norm(u), norm(v)) == (0, 6) and {norm(t) for t in points} == set(points)
        def color(a, b):
            return 0 if x(a) == x(b) else (y(a)-y(b))*pow(x(a)-x(b), -1, 5) % 5
        for a, b in combinations(points, 2):
            assert color(norm(a), norm(b)) == color(a, b)*dx*pow(dy, -1, 5) % 5
    print('Affine normalization:', len(nonzero), 'edges mapped to (0, 6) up to a color permutation')

if __name__ == '__main__':
    layer(Path(__file__).with_name('two_layer_translation_A_clique_certificate.json'))
    primes()
    rescue()
