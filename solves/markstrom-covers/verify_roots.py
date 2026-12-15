"""Check the graph witnesses and exact integral consequences at all eight roots."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def load(stem):
    return json.loads((HERE / (stem + ".json")).read_bytes())


def edge(a, b):
    return (a, b) if a < b else (b, a)


def rotate(i):
    if i < 18:
        return i // 9 * 9 + (i + 3) % 9
    return i // 3 * 3 + (i + 1) % 3


def base_checked():
    m = load("base")
    edges = set(map(tuple, m["edges"]))
    ring = {edge(i, (i + 1) % 9) for i in range(9)}
    seed = [(0, 9), (1, 11), (2, 11), (9, 10), (9, 18), (10, 11), (10, 18),
            (18, 21), (21, 22)]
    for u, v in seed:
        for j in range(3):
            ring.add(edge(u, v))
            u, v = rotate(u), rotate(v)
    assert ring == edges and len(edges) == len(m["edges"]) == 36
    assert {edge(rotate(u), rotate(v)) for u, v in edges} == edges
    assert Counter(v for e in edges for v in e) == {i: 3 for i in range(24)}
    tree = set(map(tuple, m["spanning_tree"]))
    chords = list(map(tuple, m["chords"]))
    assert len(tree) == 23 and tree <= edges
    assert set(chords) == edges - tree and len(chords) == 13
    seen = {0}
    for _ in range(24):
        for a, b in tree:
            if a in seen or b in seen:
                seen.update((a, b))
    assert seen == set(range(24))
    return m, edges, {e: i for i, e in enumerate(chords)}


def minus(a, b, k=1):
    return tuple(x - k*y for x, y in zip(a, b, strict=True))


def combinations_in(history):
    # Reduce modulo the integral span. No division by a nonunit is allowed.
    pivots = []
    units = [tuple(int(i == j) for i in range(len(history))) for j in range(len(history))]

    def reduce(row):
        w = (0,) * len(history)
        result = tuple(row)
        for j, x, c in pivots:
            q = result[j] * x[j]
            result = minus(result, x, q)
            w = minus(w, c, -q)
        return result, w

    for i, original in enumerate(history):
        rem, coeffs = reduce(original)
        j = next(k for k, a in enumerate(rem) if abs(a) == 1)
        pivots.append((j, rem, minus(units[i], coeffs)))

    def identity(row):
        residue, w = reduce(row)
        assert not any(residue)
        assert all(a == sum(z * h[j] for z, h in zip(w, history, strict=True))
                   for j, a in enumerate(row))
        return w
    return reduce, identity


def inspect():
    assert __debug__, "Assertions must be enabled"
    model, edges, chords = base_checked()
    data = load("roots")
    stats = Counter()
    used = set()

    def walk(path, simple=True):
        assert len(path) >= 3
        if simple:
            assert len(set(path)) == len(path)
        assert all(type(v) is int and 0 <= v < 24 for v in path)
        pairs = set()
        prefix = [(0,) * 13]
        for u, v in zip(path, path[1:] + path[:1], strict=True):
            e = edge(u, v)
            assert e in edges
            pairs.add(e)
            row = list(prefix[-1])
            if e in chords:
                row[chords[e]] += 1 if u < v else -1
            prefix.append(tuple(row))
        return pairs, prefix

    def clause(desc):
        cycles = desc["cycles"]
        info = [walk(c) for c in cycles]
        vertices = set(sum(cycles, []))
        if "path" in desc:
            a, b = map(set, cycles)
            path = desc["path"]
            assert a.isdisjoint(b)
            assert len(set(path)) == len(path) >= 2
            assert path[0] in a and path[-1] in b
            assert vertices.isdisjoint(path[1:-1])
            assert all(edge(u,v) in edges for u,v in zip(path, path[1:]))
            assert len(a) + len(b) + 2 * (len(path)-1) in (8, 16)
            vertices.update(path)
            stats["dumbbells"] += 1
        else:
            assert len(info) == 3
            pairs = [e for e, _ in info]
            union = set.union(*pairs)
            assert 2 * len(union) in (8, 16, 32)
            # Recover the three paths as the pairwise edge intersections.
            paths = [p & q for p, q in combinations(pairs, 2)]
            assert all(paths) and sum(map(len, paths)) == len(union)
            assert set.union(*paths) == union
            assert {frozenset(p | q) for p, q in combinations(paths, 2)} == set(map(frozenset, pairs))
            common = None
            interiors = set()
            for path in paths:
                deg = Counter(v for e in path for v in e)
                ends = {v for v, k in deg.items() if k == 1}
                mid = set(deg) - ends
                assert len(ends) == 2 and all(deg[v] == 2 for v in mid)
                if common is None:
                    common = ends
                assert ends == common and interiors.isdisjoint(mid)
                interiors.update(mid)
                seen = {min(ends)}
                for _ in range(len(path)):
                    for u, v in path:
                        if u in seen or v in seen:
                            seen.update((u,v))
                assert seen == set(deg)
            stats["thetas"] += 1
        return vertices, tuple(prefix[-1] for _, prefix in info)

    clauses = [clause(d) for d in data["clauses"]]
    targets = []
    for c in model["witness_cycles"]:
        assert len(c) == 16
        targets.append((set(c), walk(c)[1][-1]))
    assert len(targets) == 228
    result = {}
    covered = set()
    for label, tree in data["trees"].items():
        root = int(label)
        covered.update((root, rotate(root), rotate(rotate(root))))
        relevant = {i: row for i, (vs, row) in enumerate(targets) if root in vs}

        def visit(node, hist):
            stats["nodes"] += 1
            if type(node) is list:
                j, children = node
                assert type(j) is int and 0 <= j < len(clauses)
                used.add(j)
                vertices, forms = clauses[j]
                assert root in vertices and len(children) == len(forms)
                return ("split", j, forms, [visit(child, hist + [f])
                        for f, child in zip(forms, children, strict=True)])
            reduce, identity = combinations_in(hist)
            if type(node) is int:
                stats["ordinary"] += 1
                assert node in relevant
                return ("simple", node, relevant[node], identity(relevant[node]))
            assert set(node) == {"walk"}
            path = node["walk"]
            assert root in path and len(path) in (8, 16, 32)
            _, prefix = walk(path, False)
            total = prefix[-1]
            eq = identity(total)
            # Every possible collision would kill a simple rooted target.
            lookup = {}
            for j, row in relevant.items():
                z, _ = reduce(row)
                for sign in (-1, 1):
                    lookup[tuple(sign*a for a in z)] = (j, sign)
            steps = []
            for b, a in combinations(range(len(path)), 2):
                if path[a] == path[b]:
                    gap = minus(prefix[a], prefix[b])
                    r, _ = reduce(gap)
                    assert any(r) and r in lookup
                    j, sign = lookup[r]
                    goal = relevant[j]
                    coeff = identity(minus(goal, gap, sign))
                    steps.append((gap, j, goal, (*coeff, sign)))
            assert steps
            stats["extra"] += 1
            stats["collisions"] += len(steps)
            return ("walk", tuple(path), total, eq, steps)

        result[root] = visit(tree, [])
    assert covered == set(range(24))
    assert used == set(range(len(clauses)))
    return result, dict(stats)


if __name__ == "__main__":
    _, stats = inspect()
    print("Verified rooted proof", stats)
