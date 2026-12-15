"""Count the schedules by dynamic programming, independently of the formula."""
from math import factorial, comb
from functools import cache
from itertools import product, combinations
from fractions import Fraction


def schedules(r, c):
    cells = list(product(range(c), range(r)))
    dependencies = [sum(1 << i for i, (g, v) in enumerate(cells)
                        if g < h and v != u) for h, u in cells]

    @cache
    def count(used):
        if used == (1 << len(cells)) - 1:
            return 1
        return sum(count(used | (1 << j)) for j, req in enumerate(dependencies)
                   if not (used >> j) & 1 and used & req == req)

    via_order = count(0)
    prediction = factorial(r) * (factorial(r) + factorial(r-1))**(c-1)
    assert via_order == prediction
    return via_order * factorial(c)


def cover(n):
    # One count from the independent sets in each four-column graph.
    vertices = n + 1
    a, b = divmod(vertices, 4)
    required = (4 - b) * comb(a, 2) + b * comb(a + 1, 2)
    via_columns = (n * required + 3) // 4
    # Another count from the columns needed by every set of five rows.
    via_rows = ((n - 3) * comb(vertices, 2) + 9) // 10
    # Missing a repeated collision in a five-row set gives a five-clique
    # in the complement. A five-row set can be missed at most three times.
    def edges(t):
        a, b = divmod(t, 4)
        return (4 - b) * comb(a, 2) + b * comb(a + 1, 2)

    sampled = max(Fraction(n * edges(t) - 3 * comb(t, 5), comb(t, 2))
                  for t in range(5, vertices + 1)) * comb(vertices, 2)
    gap = (Fraction(n * vertices * (vertices - 4), 8) -
           Fraction(480 * comb(vertices, 5), vertices**3))

    def ceiling(v):
        return -(-v.numerator // v.denominator)
    lower = max(via_rows, via_columns, ceiling(gap), ceiling(sampled))
    construction = (n - 3) * edges(vertices)
    assert ceiling(sampled) >= via_rows
    assert lower <= construction
    return via_rows, ceiling(sampled), ceiling(gap), lower, construction


def check_gap(v):
    edges = list(combinations(range(v), 2))
    clique_masks = [sum(1 << i for i,(a,b) in enumerate(edges) if a in t and b in t)
                    for t in combinations(range(v), 5)]
    for graph in range(1 << len(edges)):
        z = sum((graph & mask) == mask for mask in clique_masks)
        e = graph.bit_count()
        assert v**3 * (8*e - 3*v**2) <= 1280*z
    return 1 << len(edges)


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    for r in range(3, 10):
        for c in range(2, r + 1):
            total = schedules(r, c)
            if r == c:
                print(f"Order condition on {r} by {c}: {total:,}")
                if r == 4:
                    assert total == 15552000
    print(f"Five-clique inequality checked on {sum(check_gap(v) for v in (5,6)):,} graphs.")
    print("holes | five rows | sampled | density | best | cover construction")
    for n in [4, 5, 6, 7, 8, 9, 10, 20, 100, 1000]:
        print(n, *cover(n), sep=" | ")


if __name__ == "__main__":
    main()
