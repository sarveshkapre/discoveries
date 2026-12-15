"""Independent checks on the extremal lists, including every individual cut value."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def numbers(path):
    return [tuple(map(int, line.split())) for line in (ROOT / path).read_text().splitlines()]


def adjacent(g, i, j):
    return bool(g[i] & (1 << j))


def validate(g):
    n = len(g)
    maximal = True
    for i in range(n):
        assert 0 <= g[i] < (1 << n) and not adjacent(g, i, i)
        for j in range(i):
            assert adjacent(g, i, j) == adjacent(g, j, i)
            if adjacent(g, i, j):
                assert not (g[i] & g[j])
            elif not (g[i] & g[j]):
                maximal = False
    return maximal


def degree(g):
    return tuple(sorted(m.bit_count() for m in g))


def connected(g):
    seen = 1
    while True:
        before = seen
        for i, row in enumerate(g):
            if seen & (1 << i):
                seen |= row
        if seen == before:
            return seen == (1 << len(g)) - 1


def isomorphic(g, h):
    if len(g) != len(h) or degree(g) != degree(h):
        return False

    def local(a, x):
        return tuple(sorted(row.bit_count() for i, row in enumerate(a) if adjacent(a, x, i)))

    labels = [local(h, i) for i in range(len(h))]
    candidates = [[j for j, val in enumerate(labels) if val == local(g, i)]
                  for i in range(len(g))]
    order = sorted(range(len(g)), key=lambda v: (len(candidates[v]), -g[v].bit_count()))
    image = {}

    def extend():
        if len(image) == len(g):
            return True
        v = order[len(image)]
        used_twins = set()
        for w in candidates[v]:
            if w in image.values() or h[w] in used_twins:
                continue
            used_twins.add(h[w])
            if all(adjacent(g, v, a) == adjacent(h, w, b) for a, b in image.items()):
                image[v] = w
                if extend():
                    return True
                del image[v]
        return False
    return extend()


def cut_value(g):
    # Compute e(S) by stripping one vertex, for every subset independently of Gray order.
    full = (1 << len(g)) - 1
    edges = bytearray(full + 1)
    for s in range(1, full + 1):
        t = s & (s - 1)
        vertex = (s ^ t).bit_length() - 1
        edges[s] = edges[t] + (g[vertex] & t).bit_count()
    return min(edges[s] + edges[full ^ s] for s in range((full + 1) // 2))


def chromatic(g):
    order = sorted(range(len(g)), key=lambda v: -g[v].bit_count())
    colors = [-1] * len(g)

    def extend(i, used, limit):
        if i == len(g):
            return True
        v = order[i]
        banned = {c for j, c in enumerate(colors) if adjacent(g, v, j)}
        for c in range(min(used + 1, limit)):
            if c not in banned:
                colors[v] = c
                done = extend(i + 1, max(c + 1, used), limit)
                colors[v] = -1
                if done:
                    return True
        return False

    return next(k for k in range(1, len(g) + 1) if extend(0, 0, k))


def blowup_five(k):
    return tuple(sum(1 << j for j in range(5 * k) if (i // k - j // k) % 5 in (1, 4))
                 for i in range(5 * k))


def check():
    assert __debug__, "Run with assertions enabled"
    totals = numbers("saturation.txt")
    assert [row[0] for row in totals] == list(range(1, 22))
    # House of Graphs, Maximal triangle-free graphs, orders 3 to 18.
    assert [row[1] for row in totals[2:18]] == [
        1, 2, 3, 4, 6, 10, 16, 31, 61, 147, 392, 1274, 5036, 25617, 164796, 1337848]
    counts = {}
    for line in (ROOT / "through12.tsv").read_text().splitlines():
        family, n, c, b, multiplicity = line.split()
        if family == "triangle-free":
            key = (int(n), int(c), int(b))
            assert key not in counts
            counts[key] = int(multiplicity)
    assert (ROOT / "through12.tsv").read_bytes().startswith((ROOT / "census.tsv").read_bytes())
    # OEIS A024607, connected graphs only.
    assert [sum(t for (m, c, b), t in counts.items() if m == n) for n in range(1, 13)] == [
        1, 1, 1, 3, 6, 19, 59, 267, 1380, 9832, 90842, 1144061]
    examples = defaultdict(list)
    for n, b, maximal, *g in numbers("extremal.txt"):
        assert len(g) == n and 1 <= n <= 21
        assert totals[n - 1][2] == b and validate(g) == maximal
        assert cut_value(g) == b
        examples[n].append((g, maximal, chromatic(g)))
    for n, kept, b, top, count in totals:
        models = examples[n]
        assert len(models) == count and sum(m for g, m, c in models) == top
        assert 1 <= top <= kept
        for (g, _, _), (h, _, _) in combinations(models, 2):
            assert not isomorphic(g, h)
        if n <= 12:
            dist = Counter(c for g, m, c in models if connected(g))
            assert dist == {c: t for (a, c, cost), t in counts.items() if a == n and cost == b}
            assert b == max(cost for (a, c, cost) in counts if a == n)
        if n % 5 == 0:
            assert count == 1 and b == (n // 5) ** 2
            assert isomorphic(models[0][0], blowup_five(n // 5))
        print(n, b, top, count, dict(sorted(Counter(c for g, m, c in models).items())))

    match = {}
    for n, c, b, *g in numbers("selected.txt"):
        assert len(g) == n
        validate(g)
        assert connected(g) and chromatic(g) == c and cut_value(g) == b
        assert sum(isomorphic(g, h) for h, _, _ in examples[n]) == 1
        assert (n, c) not in match
        match[n, c] = g
    assert set(match) == {(10, 3), (11, 4), (12, 3), (12, 4)}
    grotzsch = json.loads((ROOT / "grotzsch.json").read_bytes())
    orig = [0] * 11
    for a, b in grotzsch["edges"]:
        orig[a] |= 1 << b
        orig[b] |= 1 << a
    assert isomorphic(orig, match[11, 4])
    hub, = [i for i in range(11) if orig[i].bit_count() == 5]
    twin = [m | ((1 << 11) if m & (1 << hub) else 0) for m in orig] + [orig[hub]]
    assert isomorphic(twin, match[12, 4])
    print("All advertised extrema checked. The four-color model at 12 duplicates the apex.")


if __name__ == "__main__":
    check()
