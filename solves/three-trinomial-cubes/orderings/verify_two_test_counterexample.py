"""Replay an exact common failure of two Rolle tests, and a third exclusion."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import prod

REFERENCE = ((0, 1, 12), (2, 13, 14), (3, 15, 16))
WITNESS = ((0, 1, 2000), (124, 2001, 2002), (125, 2936, 2937))
TERMS = tuple(tuple(i + 3*c for i in term) for c in range(3)
              for term in combinations_with_replacement(range(3), 3))
MULT = tuple((1, 3, 3, 3, 6, 3, 1, 3, 3, 1) * 3)
SHARED = (0, 2, 4)
FIRST = (3, 6, 7)
SECOND = (5, 8, 9)
OTHER = ((13, 16, 17), (14, 15, 19))
ROWS = (SHARED, FIRST, SECOND, *OTHER)


def labeled_powers(support):
    exponents = sum(support, ())
    return tuple(sum(exponents[k] for k in term) for term in TERMS)


def weights(powers, row):
    low, mid, high = (powers[i] for i in row)
    p, q = mid - low, high - mid
    assert p > 0 and q > 0
    return q, -p-q, p


def direction(powers, row):
    return tuple(sum(w * TERMS[i].count(k) for i, w in zip(row, weights(powers, row)))
                 for k in range(9))


def height_ratio(heights, powers, row):
    return prod(Fraction(heights[i])**w for i, w in zip(row, weights(powers, row)))


def projected_ratio(coefficients, powers, row):
    # Eliminate the 27 other powers directly, then use the three-term minimum.
    selected = {powers[i] for i in row}
    u, v, w = [coefficients[powers[i]] * prod(powers[i]-z for z in powers if z not in selected)
               for i in row]
    assert u*v < 0 and v*w < 0
    q, _, p = weights(powers, row)
    return ((abs(u)/abs(v))**q * (abs(w)/abs(v))**p
            * Fraction((p+q)**(p+q), p**p*q**q))


def verify():
    ref, e = map(labeled_powers, (REFERENCE, WITNESS))
    order = sorted(range(30), key=ref.__getitem__)
    assert len(set(ref)) == len(set(e)) == 30
    assert order == sorted(range(30), key=e.__getitem__)
    print("All 30 labeled powers retain their strict order.")

    h = [MULT[i]*prod(abs(v-w) for w in e if w != v) for i, v in enumerate(e)]
    ratios = {row: height_ratio(h, e, row) for row in ROWS}
    for a, b in ((SHARED, FIRST), (SHARED, SECOND), OTHER):
        assert all(x+y == 0 for x,y in zip(direction(e,a), direction(e,b)))
    pairs = [ratios[SHARED]*ratios[row] for row in (FIRST, SECOND)]
    denominator = 10**8
    for n, r in zip((88609522, 80044272), pairs):
        assert n * r.denominator < denominator * r.numerator < (n+1) * r.denominator
        print(f"Exact interval for paired product: ({n}/{denominator}, {n+1}/{denominator})")

    candidate_masks = []
    for mask in range(512):
        signs = [(-1)**sum((mask >> k) & 1 for k in TERMS[i]) for i in order]
        changes = sum(a != b for a,b in zip(signs, signs[1:]))
        if changes >= 28:
            candidate_masks.append((mask, changes))
    assert candidate_masks == [(210, 28), (301, 28)]
    magnitudes = [Fraction(1)]*9
    magnitudes[2] = Fraction(1, 2**28)
    results = []
    for mask, _ in candidate_masks:
        coefficients = Counter()
        # Ordered multiplication independently reconstructs the multinomial factors.
        for c, support in enumerate(WITNESS):
            inputs = [magnitudes[3*c+i] * (-1)**((mask >> (3*c+i)) & 1) for i in range(3)]
            for i,j,k in product(range(3), repeat=3):
                coefficients[support[i]+support[j]+support[k]] += inputs[i]*inputs[j]*inputs[k]
        assert set(coefficients) == set(e)
        direct = {row: projected_ratio(coefficients, e, row) for row in ROWS}
        assert all(0 < direct[row] < 1 for row in (SHARED, FIRST, SECOND))
        assert [direct[SHARED]*direct[row] for row in (FIRST, SECOND)] == pairs
        alternate = direct[OTHER[0]] * direct[OTHER[1]]
        assert alternate == ratios[OTHER[0]] * ratios[OTHER[1]] and alternate > 2**2262
        results.append(direct)
    assert results[0] == results[1]
    print("A single dyadic coefficient assignment satisfies all three original projections strictly.")
    print("Another pair has product > 2^2262 for both 28-change sign assignments.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify()
