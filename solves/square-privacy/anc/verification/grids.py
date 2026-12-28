"""Check the four figures and the nine-symbol example with exact arithmetic.

Run with python3 -IB verification/grids.py from the anc directory.
The count uses all four coordinates directly and filters by the zero sum.
No rank or moment formula is used to compute the observed probabilities.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product


if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

V = tuple(product(range(3), repeat=2))
zero, one, i = (0, 0), (1, 0), (0, 1)
p = Q(2, 5)


def add(*vectors):
    return tuple(sum(column) % 3 for column in zip(*vectors))


def square(v):
    a, b = v
    return ((a*a-b*b) % 3, 2*a*b % 3)


def smaller_ratio(positive, negative):
    assert positive + negative > 0
    return min(positive, negative) / max(positive, negative)


def table():
    result = defaultdict(dict)
    for x, y, h, k in product(V, repeat=4):
        if add(x, y, h, k) != zero:
            continue
        # In characteristic three the midpoint of h,k is x+y.
        t = add(h, (-(x[0]+y[0]), -(x[1]+y[1])))
        assert t not in result[x, y]
        result[x, y][t] = add(*(square(v) for v in (x, y, h, k)))
    assert len(result) == 81
    assert all(set(v) == set(V) for v in result.values())
    return result


rows = table()
views = ((zero, zero), (one, i))
lines = tuple(frozenset(v for v in V if v[axis] == pos)
              for pos in range(3) for axis in (1, 0))
A, B = lines[0], lines[2]  # A rule is identified by its minority cells.


def count(negative_cells):
    return {z: sum(v not in negative_cells for v in choices.values())
            for z, choices in rows.items()}


def check_opening(rule, expected_total, view, expected_ratio):
    counts = count(rule)
    total = sum(counts.values())
    assert total == expected_total
    assert counts[view] == 4
    ratios = {z: smaller_ratio(Q(c, total), Q(9-c, 729-total))
              for z, c in counts.items()}
    assert ratios[view] == min(ratios.values()) == expected_ratio
    print(f"Figure 1. {total} positive, {729-total} negative, "
          f"example and minimum ratio at size four {ratios[view]}")


check_opening(A, 468, views[0], Q(29, 65))
check_opening(B, 495, views[1], Q(104, 275))

for rule, view_index, expected in ((A, 0, 4), (B, 1, 4), (A, 1, 7)):
    view = views[view_index]
    cells = rows[view]
    assert all(cells[a, b][1] == (view_index+a*b) % 3 for a, b in V)
    assert count(rule)[view] == expected
    print("Figure 2. Rows, top to bottom, with sign",
          " / ".join(" ".join(str(cells[a, b][1]) +
                      ("-" if cells[a, b] in rule else "+")
                      for a in range(3)) for b in (2, 1, 0)))
    if rule == A:
        pos, neg = Q(expected, 468), Q(9-expected, 261)
        assert abs(pos-neg)/(pos+neg) == (Q(18, 47), Q(99, 307))[view_index]

# Each of the nine offsets is realized in the table at t = 0.
offsets = {}
for view, cells in rows.items():
    u = cells[zero]
    assert offsets.setdefault(u, cells) == cells
    for t, value in cells.items():
        assert value == add(u, square(t), square(t))
assert set(offsets) == set(V)


def histogram(rule):
    for cells in offsets.values():
        yield sum(v not in rule for v in cells.values())


excess = Counter(2*(c-6) for c in histogram(A))
assert excess == {-4: 3, 2: 6}
assert sum(x*n for x, n in excess.items()) == 0
assert sum(x*x*n for x, n in excess.items()) == 9*8
print("Figure 3. Excess per offset", dict(sorted(excess.items())))

# Representatives up to exchanging the two labels. Compare exact limiting
# ratios via the uniform-input sign proportion, as justified in Lemma 2.
scores = {}
for s in range(1, 5):
    for negative in combinations(V, s):
        rule = frozenset(negative)
        scores[rule] = min(smaller_ratio(Q(c, 9-s), Q(9-c, s))
                           for c in histogram(rule))
assert len(scores) == 255 and max(scores.values()) == p
best = {rule for rule, value in scores.items() if value == p}
assert best == set(lines)
for rule in best:
    counts = count(rule)
    total = sum(counts.values())
    ratio = min(smaller_ratio(Q(c, total), Q(9-c, 729-total))
                for c in counts.values())
    assert ratio == (Q(29, 65) if zero in rule else Q(104, 275))
    for u, cells in offsets.items():
        assert sum(v in rule for v in cells.values()) == (5 if u in rule else 2)
assert {rule for rule in best if zero in rule} == set(lines[:2])
print("Figure 4. All 255 rules up to sign. Six optimal in the limit.")
print("Two meet the local equation and orientation in Theorem 4.")
print("PASS")
