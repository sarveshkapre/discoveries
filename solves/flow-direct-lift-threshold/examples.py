"""Sharp cycle examples. Python 3, standard library only.

The first n edges of an Example form its induced cycle.
Vertices of type 0, 1 and 2 belong to X, Y and Z respectively.
For the cubic examples, rotation gives the order of neighbours
around each vertex in an orientable embedding.
"""
from itertools import product


def blocks(k, c, t, s):
    """Return the two numbers of pairs."""
    def number(d):
        return max((k + t + d - 1) // d, (k + s + d - 3) // (d - 2))

    assert k >= 6 and 3 <= c <= k - 3 and t >= 0 and s >= 0
    return number(c), number(k - c)


class Example:
    def __init__(self, k, c, upper, lower):
        self.k, self.c = k, c
        labels = [r for u in upper for r in (k - c + 1, k - c + 1 + u)]
        labels += [r for v in lower for r in (1, 1 + v)]
        self.n = n = len(labels)
        self.edges = [(j, (j + 1) % n, r) for j, r in enumerate(labels)]
        self.kind = [2, 0] * len(upper) + [2, 1] * len(lower)
        self.rotation = {}
        self.side = [i % 2 for i in range(n)]

    def new(self, kind, side=None):
        self.side.append(side)
        self.kind.append(kind)
        return len(self.kind) - 1

    def div(self, delta=0):
        balance = [0] * len(self.kind)
        for j, (v, w, r) in enumerate(self.edges):
            value = (r + (delta if j < self.n else 0)) % self.k
            assert value != 0
            balance[v] += value
            balance[w] -= value
        return balance


def split(z, k):
    a = 1 if z % k != 1 else 2
    return a, (z - a) % k


def bipartite(k, c, t=0, s=0):
    a, b = blocks(k, c, t, s)
    g = Example(k, c, [c - 2] * a, [k - c - 2] * b)
    for part, extra in enumerate((a * (c - 2) - k, b * (k - c - 2) - k)):
        for _ in range(extra):
            g.edges.append((g.new(part, 1), g.new(2, 0), k - 1))
    width = max(2, t, s)
    for part in range(3):
        bit = int(part != 2)
        rows = [i for i, j in enumerate(g.kind) if j == part]
        while len(rows) + 2 < width:
            rows.append(g.new(part, bit))
        initial = g.div()
        target = [(-initial[v]) % k for v in rows]
        assert sum(target) % k == 0
        entries = [split(z, k) for z in target]
        for value in split(-sum(x for x, _ in entries), k):
            rows.append(g.new(part, bit))
            entries.append((value, k - value))
        cols = [g.new(part, 1 - bit) for _ in range(width + width % 2)]
        for v, (x, y) in zip(rows, entries):
            g.edges.extend(((v, cols[0], x), (v, cols[1], y)))
            for r, u in zip(cols[2::2], cols[3::2]):
                g.edges.extend(((v, r, x), (v, u, k - x)))
    return g


def pieces(k, cap):
    q, r = divmod(k, cap)
    return [cap] * q + ([r] if r else [])


def cubic(k, c):
    blocks(k, c, 0, 0)
    g = Example(k, c, pieces(k, c - 2), pieces(k, k - c - 2))
    n, div = g.n, g.div()

    def join(part, leaves):
        outside = part == 2
        assert len(leaves) >= 2
        if len(leaves) == 2:
            # Replace a chord by K4 minus an edge, with one port at each end.
            v, w = leaves
            a, b, h, d = [g.new(part) for _ in range(4)]
            r = div[w] % k
            x, y = [i for i in range(1, k) if i != r][:2]
            g.edges.extend([(v, a, r), (a, b, x), (a, h, (r - x) % k),
                            (b, h, (x - y) % k), (b, d, y),
                            (h, d, (r - y) % k), (d, w, r)])
            g.rotation.update({a: (v, b, h), b: (d, h, a),
                               h: (a, b, d), d: (w, h, b)})
            return
        first_new = len(g.kind)
        current = leaves[0]
        charge = div[current] % k
        for j in range(1, len(leaves) - 1):
            parent = g.new(part)
            leaf = leaves[j]
            g.edges.extend([(parent, current, charge), (parent, leaf, div[leaf] % k)])
            if current >= n:
                l, r = g.rotation[current]
                g.rotation[current] = (l, r, parent)
            g.rotation[parent] = (current, leaf)
            current = parent
            charge = (charge + div[leaf]) % k
            assert charge != 0
        g.edges.append((current, leaves[-1], div[leaves[-1]] % k))
        g.rotation[current] += (leaves[-1],)
        if outside:
            for v in range(first_new, len(g.kind)):
                g.rotation[v] = g.rotation[v][::-1]

    for part in range(3):
        partial, leaves = 0, []
        for v in range(n):
            if g.kind[v] == part:
                assert div[v] % k
                leaves.append(v)
                partial = (partial + div[v]) % k
                if partial == 0:
                    join(part, leaves)
                    leaves = []
        assert not leaves
    for v, w, _ in g.edges[n:]:
        if w < n:
            v, w = w, v
        if v < n:
            prev, nxt = (v - 1) % n, (v + 1) % n
            g.rotation[v] = (nxt, prev, w) if g.kind[v] == 2 else (nxt, w, prev)
    return g


def check(g, t=0, s=0):
    k, c, n = g.k, g.c, g.n
    # Find both minima by scanning the underlying integer constraints.
    nums = [next(j for j in range(k + t + s + 1)
                 if j * d >= k + t and j * (d - 2) >= k + s)
            for d in (c, k - c)]
    assert n == 2 * sum(nums)
    assert len(g.kind) == len(g.side)
    adj = [set() for _ in g.kind]
    cross = [[], [], []]
    for j, (v, w, r) in enumerate(g.edges):
        assert 0 <= v < len(adj) and 0 <= w < len(adj)
        assert v != w and w not in adj[v] and 1 <= r < k
        if j < n:
            assert v == j and w == (v + 1) % n
        else:
            assert max(v, w) >= n
        adj[v].add(w)
        adj[w].add(v)
        u, h = g.kind[v], g.kind[w]
        if u != h:
            cross[u].append((1, j, r))
            cross[h].append((-1, j, r))
    reached, pending = {0}, [0]
    while pending:
        v = pending.pop()
        pending.extend(adj[v] - reached)
        reached.update(adj[v])
    assert len(reached) == len(adj)
    for inc in (0, c):
        assert all(b % k == 0 for b in g.div(inc))
    for d in range(-2 * k + 2, 2 * k - 1):
        if d % k != c:
            continue
        # Minimum possible cut sum, allowing independent edge choices.
        score = 0
        for sign, j, r in cross[int(d < 0)]:
            choices = [sign * x for x in (r, r - k)
                       if 1 <= abs(x + (d if j < n else 0)) < k]
            if not choices:
                break
            score += min(choices)
        else:
            assert score == k
    if g.rotation:
        assert all(g.kind[v] == g.kind[w] for v, w, _ in g.edges[n:])
        for v, row in enumerate(adj):
            assert len(row) == len(g.rotation[v]) == 3 and row == set(g.rotation[v])
        # Count faces of the specified orientable rotation system.
        darts = {(v, w) for v, row in enumerate(adj) for w in row}
        faces = 0
        while darts:
            start = v, w = next(iter(darts))
            faces += 1
            while True:
                darts.remove((v, w))
                rot = g.rotation[w]
                v, w = w, rot[(rot.index(v) + 1) % 3]
                if (v, w) == start:
                    break
        assert len(adj) - len(g.edges) + faces == 2
    else:
        assert all(g.side[v] != g.side[w] for v, w, _ in g.edges)
        for j in range(3):
            # Every cut splits at least one complete block or isolates one block.
            parts = [{i for i, b in enumerate(g.side) if b == bit and g.kind[i] == j}
                     for bit in range(2)]
            assert min(map(len, parts)) >= max(t, s, 2)
            assert all(parts[1] <= adj[i] for i in parts[0])
            assert len(cross[j]) >= t
            assert sum(idx >= n for _, idx, _ in cross[j]) >= s
    return len(adj), len(g.edges)


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable the checks.')
    cases = 0
    for k in range(6, 71):
        for c in range(3, k - 2):
            check(cubic(k, c))
            cases += 1
    print(cases, 'simple cubic examples with spherical rotation systems')
    tests = [(0, 0), (5, 2), (20, 0), (20, 5), (0, 8), (1, 1)]
    count = 0
    for k in range(6, 18):
        for c, (t, s) in product(range(3, k - 2), tests):
            check(bipartite(k, c, t, s), t, s)
            count += 1
    print(count, 'simple bipartite examples with both cut bounds')
    for t, s in tests[:4]:
        g = bipartite(7, 3, t, s)
        print(f'k=7 c=3 t={t} s={s} length={g.n}')


if __name__ == '__main__':
    main()
