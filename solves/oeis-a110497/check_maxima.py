"""Compute the two histories independently. No shift or head condition is assumed."""
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import permutations


@cache
def frontier(xs: tuple[int, ...]) -> tuple[tuple[int, int], ...]:
    """Undominated (numerator, denominator) pairs over the multiset xs."""
    if not xs:
        return ((1, 0),)
    candidates = set()
    for i, x in enumerate(xs):
        if i and xs[i - 1] == x:
            continue
        for p, q in frontier(xs[:i] + xs[i + 1:]):
            candidates.add((x * p + q, p))
    # Prepending any positive coefficient preserves coordinatewise dominance.
    keep = []
    q_high = -1
    for p, q in sorted(candidates, reverse=True):
        if q > q_high:
            keep.append((p, q))
            q_high = q
    return tuple(keep)


def literal(xs: tuple[int, ...]) -> Fraction:
    result = Fraction(xs[-1])
    for x in reversed(xs[:-1]):
        result = x + 1 / result
    return result


def build(coordinate: int, count: int) -> list[int]:
    values = [1]
    while len(values) < count:
        key = tuple(sorted(values))
        score = max(p[coordinate] for p in frontier(key))
        if len(key) <= 7:
            exact = (literal(t) for t in set(permutations(key)))
            assert score == max((x.numerator, x.denominator)[coordinate] for x in exact)
        values.append(score)
    return values


def digest(values: list[int]) -> str:
    # Comma-joined %S/%T/%U fields at the source revisions in README.md.
    return sha256(",".join(map(str, values)).encode("ascii")).hexdigest()


if __name__ == "__main__":
    nums = build(0, 11)
    dens = build(1, 12)
    assert digest(nums) == "c4fcb1a1092e35a42d98c57168855e87542b60937f5c1ca9121324e036076662"
    assert digest(dens) == "8a69ae8a2bf650199e04bb646d3275b653b65cf4b0ddb0526a52b64507ff8063"
    assert dens[1:] == nums
    print("Matched 11 numerator terms and 12 denominator terms, including the initial 1s.")
