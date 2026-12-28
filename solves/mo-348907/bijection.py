"""Construct the two-way Sulanke maps on small rectangles. Python 3.10+.

The multigraph has one edge per content filling. Its explicit construction
is for testing, and grows very quickly. No sorted pairing of the answer sets.
"""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
from math import factorial, prod


def hc(rows):
    """Krattenthaler, arXiv:math/9807068, section 2. Zero-based coordinates."""
    d, n = len(rows), len(rows[0])
    t = [list(row) for row in rows]
    hooks = [[0] * n for _ in rows]
    for col in reversed(range(n)):
        for row in reversed(range(d)):
            i, j = row, col
            key = t[i][j]
            while True:
                east = t[i][j + 1] if j + 1 < n else float("inf")
                south = t[i + 1][j] if i + 1 < d else float("inf")
                if key <= east and key < south:
                    break
                if east + 1 < south:
                    t[i][j] = east + 1
                    j += 1
                else:
                    t[i][j] = south - 1
                    i += 1
            t[i][j] = key
            for r in range(row, i):
                hooks[r][col] = hooks[r + 1][col] + 1
            hooks[i][col] = col - j
    return t, hooks


def choose_positions(indices, size):
    """Draw in order without replacement, returning the subset and order tag."""
    pool = list(range(size))
    chosen = []
    for index in indices:
        assert 0 <= index < len(pool)
        chosen.append(pool.pop(index))
    return tuple(sorted(chosen)), tuple(sorted(range(len(chosen)), key=chosen.__getitem__))


def ascents(w):
    return sum(x < y for x, y in zip(w, w[1:]))


def standardize(tableau, height):
    d = len(tableau)
    cells = sorted((value - i - 1, i, j) for i, row in enumerate(tableau)
                   for j, value in enumerate(row))
    path = tuple(d - i for _, i, _ in cells)
    levels = [v for v, _, _ in cells]
    gap = [levels[0]]
    for pos in range(1, len(path)):
        gap.append(levels[pos] - levels[pos - 1] - (path[pos - 1] < path[pos]))
    gap.append(height - levels[-1])
    assert min(gap) >= 0 and ascents(path) + sum(gap) == height
    return path, tuple(gap)


def compress(d, n, path, slack, subset):
    """Delete the first star of each marked special bin."""
    ordinary = n + ascents(path)
    sites = Counter(value - rank for rank, value in enumerate(subset))
    free, active, residual = [], [], []
    site = 0
    for i, stars in enumerate(slack):
        runs = [0]
        for j in range(stars + 1):
            if j:
                runs[-1] += 1
            if i < ordinary or j:
                runs.extend([0] * sites[site])
                site += 1
        count = len(runs) - 1
        if i < ordinary:
            residual.extend([i] * count)
        elif count:
            assert runs[0] > 0
            runs[0] -= 1
            residual.extend([ordinary + len(active)] * (count - 1))
            active.append(i - ordinary)
        free.extend(runs)
    assert site == n + ascents(path) + sum(slack)
    assert len(free) == d * n + 1 and sum(free) + len(active) == sum(slack)
    assert len(active) + len(residual) == d
    second = tuple(i + x for i, x in enumerate(residual))
    return (path, tuple(active), second), tuple(free)


def edges(d, n, height):
    bounds = [range(1 + i - j, height + d + 1) for i in range(d) for j in range(n)]
    for values in product(*bounds):
        c = [values[i * n:(i + 1) * n] for i in range(d)]
        t, h = hc(c)
        tag, perm = choose_positions((row[0] + n - 1 for row in h), n + d - 1)
        path, gaps = standardize(t, height)
        left = ((path, tag), gaps)
        aux_l = tuple(v for row in h for v in row[1:]), perm

        small, h0 = hc([row[:-1] for row in c])
        tag, perm = choose_positions((row[-1] + n - 2 - i for i, row in enumerate(c)),
                                     n + height + d - 1)
        old, gaps = standardize(small, height)
        right = compress(d, n, old, gaps, tag)
        aux_r = tuple(v for row in h0 for v in row), perm
        yield left, aux_l, right, aux_r


def matching(neighbors):
    """Alternating paths in the support graph. Return the map from left to right."""
    mate = {}
    for root in neighbors:
        queue = deque([root])
        via = {root: None}
        while queue:
            x = queue.popleft()
            for y in neighbors[x]:
                if y not in mate:
                    while True:
                        mate[y] = x
                        if x == root:
                            break
                        x, y = via[x]
                    break
                if mate[y] not in via:
                    via[mate[y]] = x, y
                    queue.append(mate[y])
            else:
                continue
            break
        else:
            raise AssertionError("no augmenting path")
    return {x: y for y, x in mate.items()}


def augmented(d, n, height):
    graph = defaultdict(dict)
    lhs, rhs = defaultdict(set), defaultdict(set)
    for x, u, y, v in edges(d, n, height):
        assert u not in lhs[x] and v not in rhs[y]
        lhs[x].add(u)
        rhs[y].add(v)
        graph[x][y] = None
    degree = factorial(d) * prod(n - 2 - j + d - i for i in range(d) for j in range(n - 1))
    assert all(len(aux) == degree for side in (lhs, rhs) for aux in side.values())
    result = matching(graph)
    assert result.keys() == lhs.keys() and set(result.values()) == rhs.keys()
    assert len(lhs) == len(rhs)
    return result


def paths(d, n):
    """Independent direct generation in the chamber, using symbols 1 through d."""
    used = [0] * d

    def visit(prefix):
        if len(prefix) == n * d:
            yield prefix
        for i in range(d):
            if used[i] < n and (i == d - 1 or used[i] < used[i + 1]):
                used[i] += 1
                yield from visit(prefix + (i + 1,))
                used[i] -= 1

    yield from visit(())


def expected(d, n, k):
    left = {(w, tag) for w in paths(d, n) if ascents(w) == k
            for tag in combinations(range(n + d - 1), d)}
    right = set()
    for w in paths(d, n - 1):
        j = ascents(w)
        h = k - j
        if 0 <= h <= d:
            for active in combinations(range((d - 1) * (n - 1) - j), h):
                for rest in combinations(range(n + k + d - h - 1), d - h):
                    right.add((w, active, rest))
    return left, right


def build(d, n, last):
    """Return forward and inverse dictionaries for each k through last."""
    levels = []
    for k in range(last + 1):
        aug = augmented(d, n, k)
        left, right = expected(d, n, k)
        send, back = {}, {}
        for start in sorted(left):
            x, slack = start, (0,) * (d * n + 1)
            seen = set()
            while True:
                assert (x, slack) not in seen
                seen.add((x, slack))
                y, slack = aug[x, slack]
                if not sum(slack):
                    break
                x = levels[k - sum(slack)][1][y]
            assert y not in back
            send[start], back[y] = y, start
        assert set(send) == left and set(back) == right
        assert all(back[send[x]] == x for x in left)
        levels.append((send, back))
    return levels


if __name__ == "__main__":
    for d, n, last in [(2, 2, 1), (2, 3, 2), (3, 2, 2), (4, 2, 1), (3, 3, 1)]:
        maps = build(d, n, last)
        print((d, n), [len(forward) for forward, _ in maps])
