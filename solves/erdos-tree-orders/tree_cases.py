"""Census and degree screens for the vertex-count problem. Python 3.10+."""
from collections import deque
from functools import cache
from itertools import permutations


def graph(edges):
    t = {}
    for x, y in edges:
        t.setdefault(x, set()).add(y)
        t.setdefault(y, set()).add(x)
    return t


def distances(t, x):
    d = {x: 0}
    q = deque([x])
    while q:
        x = q.popleft()
        for y in t[x]:
            if y not in d:
                d[y] = d[x] + 1
                q.append(y)
    return d


def signature(t):
    def rooted(v, p):
        return '(' + ''.join(sorted(rooted(w, v) for w in t[v] if w != p)) + ')'
    vertices = set(t)
    while len(vertices) > 2:
        vertices = {x for x in vertices if len(t[x] & vertices) > 1}
    return min(rooted(x, None) for x in vertices)


def trees(k):
    previous = [()]
    for u in range(1, k):
        reps = {}
        for edges in previous:
            for v in range(u):
                expanded = edges + ((v, u),)
                reps.setdefault(signature(graph(expanded)), expanded)
        previous = list(reps.values())
    return previous


def centroid_codes(k):
    """Second generation by rooted multisets of branches at a centroid."""
    def lists(budget, largest, size=1, start=0):
        if budget == 0:
            yield ''
        for w in range(size, min(largest, budget) + 1):
            for i in range(start if w == size else 0, len(roots[w])):
                for suffix in lists(budget-w, largest, w, i):
                    yield roots[w][i] + suffix

    roots = {1: ['()']}
    for n in range(2, k//2 + 1):
        roots[n] = ['(' + z + ')' for z in lists(n-1, n-1)]
    for word in lists(k-1, k//2):
        path, edges = [0], []
        for ch in word:
            if ch == '(':
                v = len(edges) + 1
                edges.append((path[-1], v))
                path.append(v)
            else:
                path.pop()
        assert path == [0] and len(edges) == k-1
        yield signature(graph(edges))


def peel(k, g, p, b):
    return k*g - max(0, k-p+1)*max(0, g-b+1)


@cache
def options(k, E, U, p, b, d):
    """Every possible count g of lows of degree >= d, with a sum cap."""
    result = []
    for g in range(k+1):
        if g and U < d:
            continue
        cap = min(g*U, peel(k, g, p, b))
        if g*d <= E <= cap + (k-g)*min(U, d-1):
            result.append((g, cap))
    return result


@cache
def profiles(k, E, U, orientations):
    """A superset of all relevant degree prefixes. Keep its minimal elements."""
    bmax = max(b for p, b, d in orientations)
    bounds = [(d, options(k, E, U, p, b, d)) for p, b, d in orientations]

    def possible(row, total):
        i, last = len(row), row[-1]
        for d, allowed in bounds:
            if last >= d:
                if not any(g >= i and total + (g-i)*d <= cap
                           and E <= total + (g-i)*last + (k-g)*(d-1)
                           for g, cap in allowed):
                    return False
            else:
                g = sum(x >= d for x in row)
                if not any(j == g and sum(row[:g]) <= cap for j, cap in allowed):
                    return False
        return True

    def generate(row, total, last):
        if len(row) == bmax:
            yield row
            return
        left = k-len(row)
        # Next degree at least the remaining average, at most the previous.
        for x in range((E-total+left-1)//left, min(last, E-total)+1):
            child = row + (x,)
            if possible(child, total+x):
                yield from generate(child, total+x, x)

    minimal = []
    for row in generate((), 0, U):
        if not any(all(x <= y for x, y in zip(old, row)) for old in minimal):
            minimal.append(row)
    return minimal


@cache
def assignments(losses):
    return tuple(dict.fromkeys(permutations(losses)))


@cache
def place(k, layouts, degrees):
    for b, demands in layouts:
        if degrees[0] < len(demands):
            continue
        for loss in assignments(tuple(k-x for x in degrees[:b])):
            costs = sorted((sum(loss[j] for j in I) for I in demands), reverse=True)
            if all(k-cost >= i for i, cost in enumerate(costs, 1)):
                return True
    return False


def screen(t):
    k = len(t)
    dist = distances(t, 0)
    if max(distances(t, max(dist, key=dist.get)).values()) <= 5:
        return
    V = {x for x in t if len(t[x]) >= 2}
    F = {v: t[v] & V for v in V}
    branches = [v for v in V if len(t[v]) >= 3]
    if not branches or (len(branches) == 1 and len(F[branches[0]]) <= 2):
        return
    f = len(F)
    demand = max(len(t[v] - V) for v in V)
    odd = {x for x in t if dist[x] % 2}
    orientations, layouts = [], []
    for X in (odd, set(t) - odd):
        B = V - X
        A = V & X
        p = sum(len(F[v]) >= 2 for v in A) or len(A)
        orientations.append((p, len(B), len(X)))
        # All bijections are tried. This order often succeeds early.
        order = sorted(B, key=lambda v: (-sum(len(t[u])**2 for u in t[v]), v))
        index = {v: j for j, v in enumerate(order)}
        requests = tuple(sorted(tuple(sorted(index[v] for v in t[x] & B)) for x in X))
        layouts.append((len(B), requests))
    orientations, layouts = tuple(sorted(orientations)), tuple(sorted(layouts))
    upper = k*(f-2)//2
    for m in range(2*k, upper+1):
        E = k*k - 2*m
        U = min(k-1, max(f-1+demand, (k+1)*(f-2)//2 + 1-m) - 1)
        if not all(options(k, E, U, *o) for o in orientations):
            continue
        # Optional extra screen. Above these cutoffs the host search is faster.
        if m < {14: 46, 15: 52, 16: 57}[k]:
            if all(place(k, layouts, row) for row in profiles(k, E, U, orientations)):
                continue
        return m, upper


def census(k):
    assert k in (14, 15, 16)
    reps = trees(k)
    codes = {signature(graph(t)) for t in reps}
    assert len(reps) == len(codes) == {14: 3159, 15: 7741, 16: 19320}[k]
    assert codes == set(centroid_codes(k))
    cases, residual = [], 0
    for i, edges in enumerate(reps):
        interval = screen(graph(edges))
        if interval is None:
            continue
        residual += 1
        lo, hi = interval
        assert 2*lo > 7*(k-1)
        for c in range(8, k+1):
            if c*(k-1) >= 2*lo:
                cases.append((i, c, lo, hi, *(x for e in edges for x in e)))
    return len(reps), residual, cases


def stream(cases):
    return (str(len(cases)) + '\n' +
            ''.join(' '.join(map(str, row)) + '\n' for row in cases)).encode()


if __name__ == '__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Run without -O')
    sys.stdout.buffer.write(stream(census(int(sys.argv[1]))[2]))
