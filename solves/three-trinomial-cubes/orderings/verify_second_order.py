"""Exact replay for the strict order of (0,19,20), (5,6,18), (7,21,22)."""
from collections import defaultdict
from itertools import combinations_with_replacement
from math import factorial, prod

CUBIC = tuple(combinations_with_replacement(range(3), 3))
MULT = tuple(6 // prod(factorial(term.count(i)) for i in range(3)) for term in CUBIC)
TERMS = tuple(tuple(i+3*c for i in term) for c in range(3) for term in CUBIC)
SUPPORT = (0, 19, 20, 5, 6, 18, 7, 21, 22)
ROWS = ((10, 12, 14), (13, 16, 17))
# Local labels of numerator and denominator heights in each ratio.
RATIOS = (((0, 7), (2, 3)), ((4, 3), (2, 6)))


def check_order():
    e = [sum(SUPPORT[i] for i in term) for term in TERMS]
    order = sorted(range(30), key=e.__getitem__)
    assert len(set(e)) == 30
    # -w < 0, q > T, b > T and 3 < q-2w < r-2w < 3a < T.
    for low, high in ((0, 10), (19, 6), (19, 26), (16, 1), (1, 2), (2, 20), (20, 12)):
        assert order.index(low) < order.index(high)
    candidates = []
    for mask in range(512):
        signs = [(-1)**sum((mask >> i) & 1 for i in term) for term in TERMS]
        changes = sum(signs[i] != signs[j] for i, j in zip(order, order[1:]))
        if changes < 28:
            continue
        candidates.append((mask, changes))
        for row in ROWS:
            assert [e[i] for i in row] == sorted(e[i] for i in row)
            projected = [signs[i] * prod(1 if e[j] < e[i] else -1
                                         for j in order if j not in row) for i in row]
            assert projected[0] == -projected[1] == projected[2]
    assert candidates == [(202, 28), (309, 28)]
    for s, t in ((1, 0), (0, 1)):  # Both vectors depend linearly on s,t.
        weights = ((s, -s-t, t), (t-s, -t, s))
        combined = defaultdict(int)
        for row, ws in zip(ROWS, weights):
            for label, weight in zip(row, ws):
                combined[label] += weight
        for i in range(9):
            assert sum(w*TERMS[j].count(i) for j, w in combined.items()) == 0
        expected = defaultdict(int)
        for exponent, (top, bottom) in zip((s, t), RATIOS):
            for i in top:
                expected[10+i] += exponent
            for i in bottom:
                expected[10+i] -= exponent
        assert combined == expected
    print("30 distinct powers; order comparisons, coefficient cancellation, and both signs checked.")


def add(p, q, weight=1):
    result = defaultdict(int, p)
    for ij, value in q.items():
        result[ij] += weight * value
    return {ij: value for ij, value in result.items() if value}


def multiply(polys):
    result = {(0, 0): 1}
    for poly in polys:
        updated = defaultdict(int)
        for (i, j), x in result.items():
            for (k, l), y in poly.items():
                updated[i+k, j+l] += x*y
        result = updated
    return result


def absolute_affine(samples):
    # An affine form's three basis values determine its signed coefficients.
    c, x, y = samples
    coeff = {(0, 0): c, (1, 0): x-c, (0, 1): y-c}
    assert any(coeff.values()) and (min(coeff.values()) >= 0 or max(coeff.values()) <= 0)
    return {ij: abs(n) for ij, n in coeff.items() if n}


def distance_factors(u, v, labels):
    a = 1+u
    t = 3*a+v
    z = [sum((0, 1, t)[i] for i in term) for term in CUBIC]
    # z_external = numerator / scale. Each ratio uses two heights on each
    # side, so all powers of scale cancel even at the two half-integer endpoints.
    endpoints = ((-3*v, 2, 1), (3*a, 1, 1), (3*(t+1), 2, 3),
                 (3*t, 1, 8), (t+2*a, 1, 2), (2*t+a, 1, 3))
    assert sum(n for _, _, n in endpoints) == 18
    result = []
    for i in labels:
        result.append(MULT[i])
        result.extend(z[i]-w for j, w in enumerate(z) if j != i)
        for numerator, scale, copies in endpoints:
            result.extend([scale*z[i]-numerator] * copies)
    return result


def bounds(which):
    basis = ((0, 0), (1, 0), (0, 1))
    top, bottom = [[absolute_affine(samples) for samples in
                    zip(*(distance_factors(u, v, labels) for u, v in basis))]
                   for labels in RATIOS[which-1]]
    # The other two external powers are in (3,3a); use the same lower bound
    # ell on both. Its denominator is (T-3)(3a-d), its numerator den+n.
    d = 2 if which == 1 else 3
    den = multiply([absolute_affine([3*u+v for u, v in basis]),
                    absolute_affine([3*(1+u)-d for u, v in basis])])
    n = absolute_affine([2*(3+3*u+v) if which == 1 else 1+3*u+v for u, v in basis])
    return top + [add(den, n)]*2, bottom + [den]*2


def check(name, numerators, denominators):
    numerator = multiply(numerators)
    denominator = multiply(denominators)
    assert denominator and min(denominator.values()) > 0
    delta = add(numerator, denominator, -1)
    assert delta and min(delta.values()) > 0
    print(f"{name} > 1: {len(delta)} positive coefficients and zero negative before cancellation.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_order()
    a_num, a_den = bounds(1)
    b_num, b_den = bounds(2)
    check("Lower bound for B", b_num, b_den)
    check("Lower bound for A times B", a_num+b_num, a_den+b_den)
