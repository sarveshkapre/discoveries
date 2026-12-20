"""Exact replay of a simultaneous failure of the three named Rolle tests."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod

REFERENCE = ((0, 1, 12), (2, 13, 14), (3, 15, 16))
SUPPORT = ((0, 1, 4500), (650, 4501, 4502), (700, 4503, 4504))
TERMS = tuple(term for start in (0, 3, 6)
              for term in combinations_with_replacement(range(start, start+3), 3))
SHARED, U, V = (0, 2, 4), (3, 6, 7), (5, 8, 9)
D, F = (13, 16, 17), (14, 15, 19)
G, J = (23, 26, 27), (24, 25, 29)
PAIRS = ((SHARED, U), (SHARED, V), (D, F), (G, J))


def powers_and_order(support):
    x = sum(support, ())
    powers = tuple(sum(x[k] for k in term) for term in TERMS)
    assert len(set(powers)) == 30
    return powers, sorted(range(30), key=powers.__getitem__)


def weights(powers, row):
    a, b, c = (powers[i] for i in row)
    assert a < b < c
    return c-b, a-c, b-a


def ratio(heights, powers, row):
    a, b, c = row
    q, _, p = weights(powers, row)
    return Fraction(heights[a], heights[b])**q * Fraction(heights[c], heights[b])**p


def input_weights(powers, row):
    return tuple(sum(w*TERMS[i].count(k) for i, w in zip(row, weights(powers, row)))
                 for k in range(9))


def verify():
    _, ref_order = powers_and_order(REFERENCE)
    powers, order = powers_and_order(SUPPORT)
    assert order == ref_order
    print("All 30 labeled powers have the same strict order.")

    # Count the multinomial factors directly by ordered multiplication.
    counts = Counter(tuple(sorted(term)) for start in (0, 3, 6)
                     for term in product(range(start, start+3), repeat=3))
    heights = [counts[term]*prod(abs(e-z) for z in powers if z != e)
               for term, e in zip(TERMS, powers)]
    rows = (SHARED, U, V, D, F, G, J)
    factors = {row: ratio(heights, powers, row) for row in rows}
    for a, b in PAIRS:
        assert all(u+v == 0 for u, v in zip(input_weights(powers, a), input_weights(powers, b)))
    first, second, third, fourth = [factors[a]*factors[b] for a, b in PAIRS]
    for r, floor in ((first, 92388593), (second, 40296208)):
        assert floor*r.denominator < 10**8*r.numerator < (floor+1)*r.denominator
    assert (third.numerator << 1355) < third.denominator < (third.numerator << 1356)
    assert fourth > 2**4931
    print("R1 in (0.92388593, 0.92388594); R2 in (0.40296208, 0.40296209).")
    print("2^-1356 < R3 < 2^-1355. The fourth product exceeds 2^4931.")

    candidates = []
    for mask in range(512):
        signs = [(-1)**sum((mask >> k) & 1 for k in term) for term in TERMS]
        changes = sum(signs[i] != signs[j] for i, j in zip(order, order[1:]))
        if changes < 28:
            continue
        candidates.append((mask, changes))
        for row in rows:
            projected = [signs[i]*prod(1 if powers[i] > z else -1
                                       for j, z in enumerate(powers) if j not in row) for i in row]
            assert projected[0] == -projected[1] == projected[2]
    assert candidates == [(210, 28), (301, 28)]

    # Common input scale 100000 clears both denominators in the signed example.
    # Every expanded height scales by the same factor, leaving each ratio unchanged.
    magnitudes = (100000, 100000, 1, 100000, 100000, 125000, 100000, 100000, 100000)
    actual = [h*prod(magnitudes[k] for k in term) for h, term in zip(heights, TERMS)]
    individual = {row: ratio(actual, powers, row) for row in rows}
    assert all(0 < individual[row] < 1 for row in (SHARED, U, V, D, F))
    assert all(individual[a]*individual[b] == factors[a]*factors[b] for a,b in PAIRS)
    print("One rational assignment strictly satisfies all five original projections.")
    print("The fourth pair excludes 28 roots for both candidate sign masks, 210 and 301.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
