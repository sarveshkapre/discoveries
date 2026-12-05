"""Check a moving exponent family and the two cross-cube certificates."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import factorial, gcd, prod


LEFT = (0, 9, 206, 78, 255, 256, 103, 188, 193)
RIGHT = (0, 9, 210, 78, 255, 256, 103, 188, 193)
SIGNS = (1, -1, 1, -1, -1, 1, 1, -1, 1)
TERMS = sorted(
    (term for start in (0, 3, 6)
     for term in combinations_with_replacement(range(start, start + 3), 3)),
    key=lambda ids: sum(RIGHT[i] for i in ids),
)
RANK = {term: index for index, term in enumerate(TERMS)}
MULTINOMIAL = {term: 6 // prod(factorial(term.count(i)) for i in set(term)) for term in TERMS}
LOWER_POWERS = [sum(LEFT[i] for i in term) for term in TERMS]
UPPER_POWERS = [sum(RIGHT[i] for i in term) for term in TERMS]
ORIGINAL = (((0, 2, 2), (3, 4, 4), (4, 4, 4)),
            ((0, 0, 0), (0, 0, 2), (3, 3, 3)),
            ((0, 2, 2), (2, 2, 2), (4, 4, 4)))
ALTERNATE = (((6, 8, 8), (3, 4, 4), (4, 4, 4)),
             ((3, 3, 3), (6, 6, 6), (6, 6, 8)),
             ((6, 8, 8), (8, 8, 8), (4, 4, 4)))


def verify_order_and_phases():
    assert all(a < b for a, b in zip(UPPER_POWERS, UPPER_POWERS[1:]))
    assert all(a <= b for a, b in zip(LOWER_POWERS, LOWER_POWERS[1:]))
    assert [i for i, (a, b) in enumerate(zip(LOWER_POWERS, LOWER_POWERS[1:])) if a == b] == [12]
    signs = [prod(SIGNS[i] for i in term) for term in TERMS]
    assert [i for i, (a, b) in enumerate(zip(signs, signs[1:])) if a == b] == [12]
    admissible = []
    for mask in range(512):
        expanded_signs = [(-1)**sum((mask >> i) & 1 for i in term) for term in TERMS]
        changes = sum(a != b for a, b in zip(expanded_signs, expanded_signs[1:]))
        if changes >= 28:
            admissible.append(mask)
    assert admissible == [154, 357]
    phases = [sign * (-1)**i for i, sign in enumerate(signs)]
    for a, b, c in (*ORIGINAL, *ALTERNATE):
        assert RANK[a] < RANK[b] < RANK[c]
        assert phases[RANK[a]] == phases[RANK[b]] == phases[RANK[c]]

    weights = (210 * (765 - 234), 177 * (765 - 420), 177 * (420 - 234))
    reduced_weights = []
    for triple, weight in zip(ORIGINAL, weights):
        a, b, c = (UPPER_POWERS[RANK[term]] for term in triple)
        reduced_weights.append(weight * gcd(b - a, c - b))
    common = gcd(*reduced_weights)
    assert tuple(weight // common for weight in reduced_weights) == (21, 23, 31)


def height_bounds(term, right_powers):
    """Return absolute integer height factors on the indicated closed interval.

    The sole vanishing factor, if present, is divided by epsilon first.
    """
    index = RANK[term]
    low = high = MULTINOMIAL[term]
    vanishes = False
    for j, (a, b) in enumerate(zip(LOWER_POWERS, right_powers)):
        if index == j:
            continue
        u = LOWER_POWERS[index] - a
        v = right_powers[index] - b
        if u == 0:
            assert {index, j} == {12, 13}
            low *= 2
            high *= 2
            vanishes = True
        else:
            assert u * v > 0
            low *= min(abs(u), abs(v))
            high *= max(abs(u), abs(v))
    return low, high, vanishes


def verify_original_inequalities_can_hold():
    # Input magnitudes: 1 in cubes A and C, and 1/2 throughout cube B.
    epsilon_one_powers = [e + term.count(2) for e, term in zip(LOWER_POWERS, TERMS)]
    logs = {}
    for term in {term for triple in ORIGINAL for term in triple}:
        lo, hi, vanishes = height_bounds(term, epsilon_one_powers)
        scaling = -3 if term[0] in (3, 4, 5) else 0
        logs[term] = (
            None if vanishes else lo.bit_length() - 1 + scaling,
            hi.bit_length() + scaling - (32 if vanishes else 0),
        )
    for low, mid, high in ORIGINAL:
        assert logs[mid][0] is not None
        # The interpolation weight is a ratio of affine functions with positive
        # denominator, so its extrema on [0,1] are attained at the endpoints.
        for powers in (LOWER_POWERS, epsilon_one_powers):
            a, b, c = (powers[RANK[term]] for term in (low, mid, high))
            interpolation = Fraction((c - b) * logs[low][1] + (b - a) * logs[high][1], c - a)
            assert logs[mid][0] > interpolation
    print("The original three inequalities hold for 0 < epsilon <= 2^-32.")


def verify_alternate_obstruction():
    multipliers = (90 * (765 - 234), 177 * (765 - 489), 177 * (489 - 234))
    weights = Counter()
    for (low, mid, high), factor in zip(ALTERNATE, multipliers):
        a, b, c = (UPPER_POWERS[RANK[term]] for term in (low, mid, high))
        for term, scalar in ((low, b - c), (mid, c - a), (high, a - b)):
            weights[term] += factor * scalar
    common = gcd(*weights.values())
    primitive = {term: value // common for term, value in weights.items()}
    assert all(sum(weight * term.count(i) for term, weight in primitive.items()) == 0 for i in range(9))
    assert {UPPER_POWERS[RANK[t]]: w for t, w in primitive.items()} == {
        489: -23, 588: 18, 765: -12, 234: -6, 309: 11, 399: -5, 579: 17,
    }

    numerator, denominator = 1, 1
    for term, weight in primitive.items():
        assert LOWER_POWERS[RANK[term]] == UPPER_POWERS[RANK[term]]
        lo, hi, vanishes = height_bounds(term, UPPER_POWERS)
        assert not vanishes
        if weight > 0:
            numerator *= hi**weight
        else:
            denominator *= lo**(-weight)
    assert (numerator << 350) < denominator
    print("The alternate product is below 2^-350 for every 0 < epsilon <= 4.")

    boundary = defaultdict(list)
    for term, power in zip(TERMS, LOWER_POWERS):
        boundary[power].append(term)
    # A zero sum at the collision drops the support below 29. With 29 powers,
    # take the first coefficient positive and allow either sign at the tie.
    compatible = [mask for mask in range(512) if all(
        any((-1)**sum((mask >> i) & 1 for i in term) == (-1)**rank for term in terms)
        for rank, terms in enumerate(boundary.values())
    )]
    assert len(boundary) == 29 and compatible == [154]
    numerator, denominator = 1, 1
    for term, weight in primitive.items():
        e = LOWER_POWERS[RANK[term]]
        assert boundary[e] == [term]
        height = MULTINOMIAL[term] * prod(abs(e - other) for other in boundary if other != e)
        if weight > 0:
            numerator *= height**weight
        else:
            denominator *= height**(-weight)
    assert numerator < denominator
    print("The same alternate triples also exclude the 29-power endpoint.")


def verify_single_pair_limitation():
    """All 27 mixed tests are separately feasible on this different layout."""
    exponents = (0, 248, 261, 40, 48, 135, 68, 70, 80)
    by_power = {sum(exponents[i] for i in term): term for term in TERMS}
    assert len(by_power) == 30
    support = sorted(by_power)
    signs = [(-1)**sum((106 >> i) & 1 for i in by_power[e]) for e in support]
    assert [i for i, (a, b) in enumerate(zip(signs, signs[1:])) if a == b] == [12]
    phases = {e: sign * (-1)**i for i, (e, sign) in enumerate(zip(support, signs))}
    heights = {e: MULTINOMIAL[term] * prod(abs(e - d) for d in support if d != e)
               for e, term in by_power.items()}

    # The first selected binomial has unit input magnitudes in every test.
    # These are the two input magnitudes of the second binomial.
    witnesses = (
        ("2", "2"), ("3", "1/2"), ("1/5", "2/5"),
        ("2", "2"), ("3", "1/2"), ("4/5", "3/5"),
        ("1", "1"), ("1/100", "1/100"), ("1/100", "1/100"),
        ("1", "1"), ("5", "2"), ("50", "3"),
        ("1", "1"), ("9", "4"), ("100", "6"),
        ("1", "1"), ("9e-15", "9e-15"), ("9e-19", "9e-19"),
        ("3/10", "3/10"), ("3/5", "3/5"), ("287/10", "21/2"),
        ("3", "3"), ("7/10", "4/5"), ("107/100", "113/1000"),
        ("1", "1"), ("1", "1/2"), ("29/5", "9/20"),
    )
    pairs = tuple(combinations(range(3), 2))
    choices = [(left, right, first, second) for left, right in pairs
               for first, second in product(pairs, repeat=2)]
    assert len(witnesses) == len(choices) == 27
    checked = 0
    for (left, right, (i, j), (k, l)), witness in zip(choices, witnesses):
        u, v = map(Fraction, witness)
        la, lb = exponents[3 * left + i], exponents[3 * left + j]
        ra, rb = exponents[3 * right + k], exponents[3 * right + l]
        a_nodes = [3 * la + step * (lb - la) for step in range(4)]
        b_nodes = [3 * ra + step * (rb - ra) for step in range(4)]
        scaled = {e: heights[e] for e in a_nodes}
        scaled.update({e: heights[e] * u**(3 - step) * v**step for step, e in enumerate(b_nodes)})
        for a, b, c in combinations(sorted(scaled), 3):
            if not (phases[a] == phases[b] == phases[c]):
                continue
            if len({e in a_nodes for e in (a, b, c)}) == 1:
                continue
            p, q = b - a, c - b
            common = gcd(p, q)
            p, q = p // common, q // common
            assert scaled[b]**(p + q) >= scaled[a]**q * scaled[c]**p
            checked += 1
    print(f"Verified {checked} mixed inequalities across all 27 separately feasible subcube pairs.")

    combined = Counter()
    for a, b, c in ((204, 216, 218), (208, 210, 220)):
        assert phases[a] == phases[b] == phases[c]
        assert all(by_power[e][0] // 3 == 2 for e in (a, b, c))
        p, q = b - a, c - b
        common = gcd(p, q)
        p, q = p // common, q // common
        combined[a] -= q
        combined[b] += p + q
        combined[c] -= p
    assert all(sum(n * by_power[e].count(i) for e, n in combined.items()) == 0 for i in range(9))
    assert prod(heights[e]**n for e, n in combined.items() if n > 0) < prod(
        heights[e]**(-n) for e, n in combined.items() if n < 0
    )
    print("Two same-cube inequalities still exclude this layout.")


if __name__ == "__main__":
    verify_order_and_phases()
    verify_original_inequalities_can_hold()
    verify_alternate_obstruction()
    verify_single_pair_limitation()
