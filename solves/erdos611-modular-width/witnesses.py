"""Verify finite clique and hitting-set certificates directly from each labeled graph."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

root = Path(__file__).resolve().parent


def mask(vertices):
    return sum(1 << i for i in vertices)


def graph6(code):
    n = ord(code[0]) - 63
    assert 0 < n <= 22
    bits = ''.join(format(ord(c) - 63, '06b') for c in code[1:])
    assert len(bits) == 6 * ((n * (n - 1) // 2 + 5) // 6)
    return n, {(i, j) for j in range(n) for i in range(j) if bits[j * (j - 1) // 2 + i] == '1'}


def maximal_cliques(n, edges):
    neighbor = [0] * n
    for i, j in edges:
        neighbor[i] |= 1 << j
        neighbor[j] |= 1 << i
    complete = [False] * (1 << n)
    complete[0] = True
    for s in range(1, 1 << n):
        vertex = (s & -s).bit_length() - 1
        rest = s ^ (1 << vertex)
        complete[s] = complete[rest] and (rest & ~neighbor[vertex]) == 0
    return {s for s in range(1, 1 << n) if complete[s]
            and all(s & (1 << i) or not complete[s | (1 << i)] for i in range(n))}


def minimum_transversals(n, cliques):
    for k in range(1, n + 1):
        candidates = (mask(c) for c in combinations(range(n), k))
        hits = {s for s in candidates if all(s & clique for clique in cliques)}
        if hits:
            return hits
    raise ValueError('No transversal of a nonempty finite family')


def check_cert(cert):
    n, edges = graph6(cert['graph6'])
    assert n == cert['n'] and edges == {tuple(sorted(pair)) for pair in cert['edges']}
    listed = [mask(c) for c in cert['maximal_cliques']]
    cliques = maximal_cliques(n, edges)
    assert set(listed) == cliques and len(listed) == len(cliques)
    assert min(s.bit_count() for s in cliques) == cert['minimum_maximal_clique_size'] == cert['mu']
    hits = minimum_transversals(n, cliques)
    assert hits == {mask(c) for c in cert['minimum_clique_transversals']}
    tau = next(iter(hits)).bit_count()
    assert tau == cert['clique_transversal_number'] == cert['tau']
    fractional = cert['fractional_clique_transversal_certificate']
    x = list(map(Fraction, fractional['primal_vertex_weights']))
    y = list(map(Fraction, fractional['dual_clique_weights']))
    assert len(x) == n and len(y) == len(listed) and min(x + y) >= 0
    assert all(sum(x[i] for i in range(n) if s & (1 << i)) >= 1 for s in listed)
    assert all(sum(v for v, s in zip(y, listed) if s & (1 << i)) <= 1 for i in range(n))
    assert sum(x) == sum(y) == Fraction(fractional['value_numerator'], fractional['value_denominator']) == Fraction(cert['fractional_tau'])
    assert tau / sum(x) == Fraction(cert['integrality_gap_numerator'], cert['integrality_gap_denominator'])
    return n


if not __debug__:
    raise SystemExit('Run with assertions enabled.')
registry = json.loads((root / 'graphs.json').read_text())
orders = [check_cert(entry) for entry in registry]
assert len(orders) == 18
print(f'{len(orders)} labeled certificates, orders {min(orders)}–{max(orders)}: maximal cliques, all minimum transversals, and both fractional optima agree.')
n, edges = graph6('E@dW')
supports = maximal_cliques(n, set(combinations(range(n), 2)) - edges)
assert supports == {mask([0,1,2]),mask([0,1,3]),mask([1,2,4]),mask([0,2,5])}
assert next(iter(minimum_transversals(n, supports))).bit_count() == 2
half = [Fraction(1,2)] * 3 + [Fraction(0)] * 3
assert all(sum(half[i] for i in range(n) if s & (1 << i)) >= 1 for s in supports)
print('Six-vertex quotient E@dW: four maximal independent supports, transversal size 2, feasible half-weight vector of total 3/2.')
