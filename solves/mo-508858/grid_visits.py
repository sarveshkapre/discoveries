"""Exhaustive upper bound for MathOverflow 508858. Python 3.10+, no packages.

Coordinates are centered. Bit i denotes the i-th point in lexicographic order.
All geometric feasibility checks use integers. No turn coordinates are sampled.
"""

from collections import defaultdict
from itertools import permutations, product
from typing import NamedTuple


GRID = list(product((-1, 0, 1), repeat=3))
CODE = {p: 1 << i for i, p in enumerate(GRID)}
PAIRS = ((0, 1), (0, 2), (1, 2))


class Arc(NamedTuple):
    first: tuple
    last: tuple
    delta: tuple
    mask: int
    full: bool
    before: bool
    after: bool


def sub(u, v):
    return tuple(x - y for x, y in zip(u, v))


def arc(a, b):
    d = sub(b, a)
    full = all(x % 2 == 0 for x in d)
    mask = CODE[a] | CODE[b]
    if full:
        mask |= CODE[tuple((x + y) // 2 for x, y in zip(a, b))]
    # An adjacent pair on a three-point line must stop before a third hit.
    return Arc(a, b, d, mask, full, sub(a, d) in CODE, sub(b, sub(a, b)) in CODE)


ARCS = [arc(a, b) for a, b in permutations(GRID, 2)]


def outside(u, v):
    """Can a non-grid joint follow u.last and precede v.first?

    Solve t*u.delta + s*v.delta = v.first-u.last with t,s > 0.
    A zero determinant in all three projections means parallel lines.
    Collinear lists with two hits each cannot be disjoint.
    """
    a, b, c = u.delta, v.delta, sub(v.first, u.last)
    for i, j in PAIRS:
        det = a[i] * b[j] - a[j] * b[i]
        if not det:
            continue
        t = c[i] * b[j] - c[j] * b[i]
        s = a[i] * c[j] - a[j] * c[i]
        if det < 0:
            det, t, s = -det, -t, -s
        if min(t, s) <= 0 or (u.after and t >= det) or (v.before and s >= det):
            return False
        return all(t * x + s * y == det * z for x, y, z in zip(a, b, c))
    return False


def graph():
    free, shared = [], []
    for u in ARCS:
        ext, joined = [], []
        for j, v in enumerate(ARCS):
            common = u.mask & v.mask
            if not common:
                if outside(u, v):
                    ext.append(j)
            elif u.last == v.first and common.bit_count() == 1:
                joined.append(j)
        free.append(ext)
        shared.append(joined)
    print("Arcs, outside edges, shared edges:", len(ARCS),
          sum(map(len, free)), sum(map(len, shared)))
    return free, shared


def check_gaps(free):
    """No disjoint path of the form full, two-hit*, full."""
    layer = {(j, a.mask) for j, a in enumerate(ARCS) if a.full}
    sizes = []
    while layer:
        sizes.append(len(layer))
        nxt = set()
        for i, seen in layer:
            for j in free[i]:
                a = ARCS[j]
                if a.mask & seen:
                    continue
                if a.full:
                    raise AssertionError("a disjoint full-to-full gap")
                nxt.add((j, seen | a.mask))
        layer = nxt
    print("Disjoint frontier sizes:", sizes)


def rotations():
    """All 48 signed coordinate permutations, including reflections."""
    for order in permutations(range(3)):
        for signs in product((-1, 1), repeat=3):
            yield [CODE[tuple(s * p[j] for s, j in zip(signs, order))] for p in GRID]


def move(mask, transform):
    return sum(b for i, b in enumerate(transform) if mask >> i & 1)


def starts():
    # A simultaneous sign reversal at coordinate i negates both entries.
    def orbit(a):
        return tuple(sorted(min((x, y), (-x, -y)) for x, y in zip(a.first, a.last)))
    return list({orbit(a): i for i, a in enumerate(ARCS)}.values())


def enumerate_runs(free, shared):
    """Collect all possible tight runs with cost length - 1 - 2*gain <= 4."""
    result = defaultdict(set)
    edges = [[(j, 0) for j in f] + [(j, 1) for j in g] for f, g in zip(free, shared)]
    assert all(not (a.full and ARCS[j].full)
               for a, js in zip(ARCS, free) for j in js)

    def walk(i, seen, length, gain, started, loss):
        # The incomplete last gap can contain at most one repeated point.
        # A final two-hit arc may still buy one unit off the current cost.
        cost = length - 1 - 2 * gain
        if cost - int(not ARCS[i].full) > 4:
            return
        if started and not loss and cost <= 4:
            assert cost >= 0 and seen.bit_count() == 2 * length + 1
            result[length, gain].add(seen)
        if length == 13:
            return
        for j, joint in edges[i]:
            a = ARCS[j]
            used = loss + (seen & a.mask).bit_count()
            if used > int(started) or (a.full and used != int(started)):
                continue
            walk(j, seen | a.mask, length + 1, gain + int(a.full) - joint,
                 started or a.full, 0 if a.full else used)

    for i in starts():
        a = ARCS[i]
        walk(i, a.mask, 1, int(a.full) - 1, a.full, 0)
    print("First-arc representatives:", len(starts()))
    print("Tight 13-arc masks with gain >= 4:",
          sum(len(ms) for (k, g), ms in result.items() if k == 13 and g >= 4))
    return result


def test_splits(runs):
    # The first run stays in its representative orientation. Restore all
    # orientations of the other runs before testing pairwise disjointness.
    transforms = list(rotations())
    restored = {key: {move(m, t) for m in masks for t in transforms}
                for key, masks in runs.items() if key[0] - 1 - 2 * key[1] <= 2}
    print("Lengths, gains and mask counts (cost <= 2):")
    print(sorted((k, g, len(ms)) for (k, g), ms in restored.items()))
    for cuts in (0, 1, 2):
        eligible = [k for k in runs if k[0] - 1 - 2 * k[1] <= 4 - 2 * cuts]

        def possible(keys, used, first):
            if not keys:
                return True
            source = runs if first else restored
            return any(possible(keys[1:], used | mask, False)
                       for mask in source[keys[0]] if not mask & used)

        tested = 0
        for keys in product(eligible, repeat=cuts + 1):
            if sum(k for k, _ in keys) != 13 - cuts or sum(g for _, g in keys) < 4:
                continue
            tested += 1
            if possible(keys, 0, True):
                raise AssertionError(("disjoint family with at least 31 visits", keys))
        print(f"{cuts} cuts: {tested} eligible ordered profiles, no disjoint family.")

    return {(l, g, m) for (l, g), masks in restored.items() for m in masks}


if __name__ == "__main__":
    free, shared = graph()
    check_gaps(free)
    test_splits(enumerate_runs(free, shared))
    print("Upper bound 30 verified.")
