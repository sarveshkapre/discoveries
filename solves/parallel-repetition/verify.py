"""Exact finite checks for the accompanying paper. Run with Python 3."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb


@lru_cache(maxsize=None)
def survivors(m, p):
    """Integer weights for 0,...,m survivors when each disappears with chance p."""
    a, b = p.as_integer_ratio()
    return tuple(comb(m, j) * (b - a) ** j * a ** (m - j) for j in range(m + 1))


def within(weight, m, p, target):
    return weight * target.denominator <= target.numerator * p.denominator**m


def root_qualifies(copies, rounds, target):
    # Compute membership of each count separately, without the threshold formula.
    good = set(range(1, copies + 1))
    for p in reversed(rounds):
        parents = set()
        for m in range(copies + 1):
            outside = sum(w for j, w in enumerate(survivors(m, p)) if j not in good)
            if within(outside, m, p, target):
                parents.add(m)
        good = parents
    return copies in good


def direct_two_rounds(m, p):
    # Use all labeled first-round states to recover the optimal escape probability.
    candidates = []
    prefixes = list(product((0, 1), repeat=m))
    prefix_laws = [
        (p**sum(s) * (1 - p) ** (m - sum(s)), p ** (m - sum(s)))
        for s in prefixes
    ]
    for leaf_bound in sorted({v for _, v in prefix_laws}):
        forced = sum(mass for mass, v in prefix_laws if v > leaf_bound)
        candidates.append(max(forced, leaf_bound))
    return min(candidates)


def gf8_mul(x, y):
    # Polynomial basis modulo X^3 + X + 1.
    result = 0
    while y:
        if y & 1:
            result ^= x
        x <<= 1
        if x & 8:
            x ^= 0b1011
        y >>= 1
    return result


def check_field():
    # For each cap and discrepancy, verify the algebraic root-count identity in F8.
    from itertools import combinations

    count = 0
    for degree in range(1, 8):
        for rest in combinations(range(2, 8), degree - 1):
            roots = (0,) + rest
            values = []
            for x in range(8):
                value = 1
                for root in roots:
                    value = gf8_mul(value, x ^ root)
                values.append(value)
            assert {x for x, v in enumerate(values) if v == 0} == set(roots)
            for discrepancy in range(1, 8):
                scales = [s for s in range(1, 8) if gf8_mul(s, values[1]) == discrepancy]
                assert len(scales) == 1
                scaled = [gf8_mul(scales[0], v) for v in values]
                assert scaled[0] ^ scaled[1] == discrepancy and scaled.count(0) == degree
                count += 1
    return count


def main():
    p = Fraction(1, 8)
    target = p**3
    six = direct_two_rounds(6, p)
    seven = direct_two_rounds(7, p)
    assert six == Fraction(778, 262144) > target
    assert seven == target
    assert all(not root_qualifies(m, [p, p], target) for m in range(7))
    assert root_qualifies(7, [p, p], target)

    cases = passes = 0
    for p in map(Fraction, ("1/8", "1/4", "1/3", "1/2", "2/3", "3/4", "7/8")):
        for r in range(1, 7):
            for k in range(2, 9):
                m = r * k
                a, b = p.as_integer_ratio()
                tail = sum(comb(m, i) * a**i * (b - a)**(m - i) for i in range(k + 1, m + 1))
                formula = within(tail, m, p, p**k)
                assert root_qualifies(m, [p] * r, p**k) == formula
                cases += 1
                passes += formula
    print(f"Six-copy error {six}; seven-copy error {seven}.")
    print(f"Exact-copy criterion: {cases} agreements ({passes} pass, {cases-passes} fail).")
    print(f"Finite-field discrepancy identities: {check_field()} cases in F8.")


if __name__ == "__main__":
    main()
