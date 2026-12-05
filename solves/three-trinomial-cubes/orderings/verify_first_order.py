"""Check the first strict exponent ordering using only integer polynomials."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, prod

CUBIC = tuple(combinations_with_replacement(range(3), 3))
TERMS = tuple(tuple(3 * cube + i for i in monomial)
              for cube in range(3) for monomial in CUBIC)
MULT = tuple(6 // prod(factorial(t.count(i)) for i in range(3)) for t in CUBIC)
SUPPORT = (0, 1, 15, 2, 3, 22, 4, 16, 17)
ROWS = ((0, 2, 4), (3, 6, 7))


def powers(inputs):
    return [sum(inputs[i] for i in monomial) for monomial in TERMS]


def check_order():
    e = powers(SUPPORT)
    order = sorted(range(30), key=e.__getitem__)
    assert len(set(e)) == 30
    # Pure cubes give 1 < p < q < a and b < c. The remaining comparisons
    # are 3a < T, 3T < p+2r and 3T < 3b. Every one is ordinal.
    for small, large in ((6, 10), (10, 16), (16, 20), (26, 29),
                         (20, 2), (9, 15), (9, 26)):
        assert order.index(small) < order.index(large)
    candidates = []
    for mask in range(512):
        signs = [(-1)**sum((mask >> i) & 1 for i in term) for term in TERMS]
        changes = sum(signs[i] != signs[j] for i, j in zip(order, order[1:]))
        if changes < 28:
            continue
        candidates.append((mask, changes))
        for row in ROWS:
            projected = [signs[i] * prod(1 if e[i] > e[j] else -1
                                         for j in range(30) if j not in row) for i in row]
            assert projected[0] == -projected[1] == projected[2]
    assert candidates == [(233, 28), (278, 28)]
    for s, t in ((1, 0), (0, 1)):  # The weights are linear in s and t.
        weights = ((s, -s-t, t), (t-s, -t, s))
        for variable in range(3):
            assert sum(w * CUBIC[i].count(variable) for row, ws in zip(ROWS, weights)
                       for i, w in zip(row, ws)) == 0
    # An exact same-order example where the first ratio alone fails.
    other = powers((0, 513, 2575, 514, 515, 3606, 516, 2576, 2577))
    assert len(set(other)) == 30 and sorted(range(30), key=other.__getitem__) == order
    h = [MULT[i % 10] * prod(abs(z-w) for j, w in enumerate(other) if j != i)
         for i, z in enumerate(other)]
    first = Fraction(h[0]*h[7], h[2]*h[3])
    second = Fraction(h[4]*h[3], h[2]*h[6])
    assert first < 1 < first * second and second > 1
    print("512 sign assignments checked; masks 233 and 278 have 28 changes.")
    print("Both projections alternate and their coefficient weights cancel.")
    print("Same strict order with A < 1 verified by exact fractions.")


# Sparse integer polynomials in u and v. The empty dictionary is zero.
def constant(n):
    return {(0, 0): n} if n else {}


def linear_combination(*summands):
    total = defaultdict(int)
    for weight, poly in summands:
        for power, value in poly.items():
            total[power] += weight * value
    return {power: value for power, value in total.items() if value}


def difference(a, b):
    return linear_combination((1, a), (-1, b))


def product(*polys):
    result = constant(1)
    for poly in polys:
        total = defaultdict(int)
        for (i, j), x in result.items():
            for (k, l), y in poly.items():
                total[i+k, j+l] += x*y
        result = {power: value for power, value in total.items() if value}
    return result


def positive(poly):
    assert poly and min(poly.values()) > 0
    return poly


def absolute(poly):
    # Such a form has constant sign on the open positive orthant.
    return positive(poly if all(v > 0 for v in poly.values()) else difference({}, poly))


def affine(f):
    # All callers supply an explicit affine expression.
    c = f(0, 0)
    entries = {(0, 0): c, (1, 0): f(1, 0)-c, (0, 1): f(0, 1)-c}
    return {k: v for k, v in entries.items() if v}


def check_internal():
    # Here T = 3+v. The internal comparison holds for every T > 3.
    shapes = [affine(lambda u, v: sum((0, 1, 3+v)[i] for i in term))
              for term in CUBIC]
    h = [product(constant(MULT[i]), *(absolute(difference(z, w))
                 for j, w in enumerate(shapes) if j != i)) for i, z in enumerate(shapes)]
    for i, j, k, l in ((0, 7, 2, 3), (4, 3, 2, 6)):
        positive(difference(product(h[i], h[j]), product(h[k], h[l])))
    print("Both selected-cube height comparisons hold for every T > 3.")


def bounds(which):
    # a = 1+u and T = 3a+v. Keep both sides as polynomial products and
    # clear the midpoint's factor of 2 before forming its four distances.
    t = affine(lambda u, v: 3+3*u+v)
    a3 = affine(lambda u, v: 3+3*u)
    d = 2 if which == 1 else 3
    n = linear_combination((2, t)) if which == 1 else difference(t, constant(2))
    low_den = positive(product(difference(t, constant(3)), difference(a3, constant(d))))
    low_num = positive(linear_combination((1, low_den), (1, n)))
    factors = [(low_num, low_den)] * 4
    endpoints = [
        (a3, 1, 1),
        (affine(lambda u, v: 3*(4+3*u+v)), 2, 3),
        (affine(lambda u, v: 3*(3+3*u+v)), 1, 7),
        (affine(lambda u, v: (3+3*u+v) + 2*(1+u)), 1, 2),
        (affine(lambda u, v: 2*(3+3*u+v) + (1+u)), 1, 3),
    ]
    for z, scale, repeats in endpoints:
        def distance(to):
            return absolute(linear_combination((1, z), (-scale, to)))
        if which == 1:
            num = product(distance({}), distance(linear_combination((1, t), (1, constant(2)))))
        else:
            num = product(distance(linear_combination((1, t), (1, constant(1)))),
                          distance(constant(2)))
        den = product(distance(t), distance(constant(d)))
        factors.extend([(num, den)] * repeats)
    assert len(factors) == 20
    return factors


def check_lower_bound(name, factors):
    num, den = zip(*factors)
    delta = positive(difference(product(*num), product(*den)))
    print(f"{name} > 1: {len(delta)} positive coefficients, zero negative (before cancellation).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_order()
    check_internal()
    first, second = bounds(1), bounds(2)
    check_lower_bound("L2", second)
    check_lower_bound("L1 times L2", first + second)
