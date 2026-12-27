"""Exact finite checks of the growth supplement. Python 3.10+, no imports from the paper."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product


def orientation(g, seeds):
    """List parents and distances from a designated point or seed edge."""
    depth = [None] * len(g)
    parent = [None] * len(g)
    queue = list(seeds)
    for v in queue:
        depth[v] = 0
    for v in queue:
        for u in g[v]:
            if depth[u] is None:
                depth[u], parent[u] = depth[v] + 1, v
                queue.append(u)
    assert len(queue) == len(g)
    return tuple(depth), tuple(parent)


def cuts():
    """Use distances in the abstract undirected tree, without addresses."""
    count = Counter()
    largest = Counter()
    for n in range(1, 7):
        # Relabelling by increasing distance covers every unlabelled shape.
        for forest in product(*(range(i) for i in range(1, n))):
            g = [set() for _ in range(n)]
            points = [(i,) for i in range(n)]
            for i, j in enumerate(forest, start=1):
                g[i].add(j)
                g[j].add(i)
                points.append((i, j))
            opts = [orientation(g, seeds) for seeds in points]
            for depth, first in opts:
                for k in (2, 3):
                    for rest in combinations_with_replacement(opts, k - 1):
                        previous = [
                            v if v is not None and all(row[u] == v for _, row in rest) else None
                            for u, v in enumerate(first)
                        ]
                        leaders = [i for i, p in enumerate(previous) if p is None]
                        multiplicity = max(Counter(depth[v] for v in leaders).values())
                        assert multiplicity <= 2 * k
                        largest[k] = max(largest[k], multiplicity)
                        pieces = Counter()
                        for u in range(n):
                            v = u
                            while previous[v] is not None:
                                v = previous[v]
                            assert v in leaders
                            pieces[v] += 1
                        assert sum(pieces.values()) == n
                        assert n <= 2 * k * sum(
                            max(pieces[u] for u in leaders if depth[u] == d)
                            for d in set(depth[u] for u in leaders)
                        )
                        count[k] += 1
    print("Orientations (hosts, patterns, most simultaneous starts):",
          [(k, count[k], largest[k]) for k in sorted(count)])
    # The shared seed edge has no downward orientation.
    assert orientation([{1}, {0}], (0, 1)) == ((0, 0), (None, None))


@cache
def extend(tree, monotone):
    """Synchronous time. Each old vertex independently gets zero or one child."""
    p = Fraction(len(tree) + 1, len(tree) + 2) if monotone else Fraction(not tree)
    out = Counter()
    for choices in product(*(extend(t, monotone) for t in tree)):
        mass = Fraction(1)
        children = []
        for child, prob in choices:
            children.append(child)
            mass *= prob
        for more, weight in (((), 1 - p), (((),), p)):
            if weight:
                out[tuple(sorted((*children, *more)))] += weight * mass
    assert sum(out.values()) == 1
    return tuple(out.items())


@cache
def law(t, monotone):
    if t == 0:
        return (((), Fraction(1)),)
    out = Counter()
    for tree, p in law(t - 1, monotone):
        for u, q in extend(tree, monotone):
            out[u] += p*q
    assert sum(out.values()) == 1
    return tuple(out.items())


@cache
def common(tree, h):
    """Every unordered rooted shape of height at most h that embeds."""
    if h == 0 or not tree:
        return frozenset({()})
    answers = {()}
    for branch in tree:
        answers |= {tuple(sorted((*old, c))) for old in answers
                    for c in common(branch, h - 1)}
    return frozenset(answers)


@cache
def size(tree, h, all_layers):
    if h == 0:
        return 1
    return int(all_layers) + sum(size(q, h - 1, all_layers) for q in tree)


@cache
def mean(t, u, h, all_layers=True, monotone=True):
    answer = Fraction(0)
    for a, p in law(t, monotone):
        for b, q in law(u, monotone):
            feasible = common(a, h) & common(b, h)
            answer += p*q * max(size(x, h, all_layers) for x in feasible)
    return answer


def restart():
    """A finite analogue of the clock restart. Test the rate hypothesis too."""
    checks = 0
    for total in (False, True):
        for t, u, r, s, h, j in product(range(4), repeat=6):
            if max(t + r, u + s, h + j) <= 3:
                assert (mean(t, u, h, total) * mean(r, s, j, total)
                        <= mean(t + r, u + s, h + j, total))
                checks += 1
    for t, u, h in product(range(4), repeat=3):
        assert mean(t, u, h, False) <= mean(t, u, h)
        assert mean(t, u, h) <= sum(mean(t, u, j, False) for j in range(h + 1))
    print("Frontier and total restart inequalities:", checks, "plus 64 layer comparisons")
    # The non-monotone law has exactly one new vertex in the whole tree per tick.
    a, b = (mean(i, i, i, monotone=False) for i in (1, 2))
    assert (b, a*a) == (3, 4)
    print("Rejected decreasing rate example:", b, "<", a*a)


def exchange():
    # k=2, uniform, s=sqrt(2)-1. Take exp(-s R)=1/4.
    # Since s>1/3, exp(-2R)>4^-6 and L1*L2>1/4.
    assert 2 > Fraction(4, 3)**2 and Fraction(1, 2) * Fraction(1, 4) > Fraction(1, 4)**2
    n = 20
    base = sum(Fraction(1, 2**j) for j in range(1, n + 1))
    cost = Fraction(1, 4) * (Fraction(1, 2) + Fraction(1, 4))
    lower = base**2 + Fraction(1, 4**6) * (Fraction(1, 4) - cost) * base
    assert base**2 < 1 < lower
    print("Two uniform trees, cutoff 20, exchange return strictly exceeds", lower)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    cuts()
    restart()
    exchange()
