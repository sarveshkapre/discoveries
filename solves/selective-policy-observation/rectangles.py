"""Direct finite checks. Python 3.10+. Zero is a blank, colors are 1 through q."""
from itertools import product
from math import gcd


def masks(n, m):
    rows = [tuple(range(m*i, m*i+m)) for i in range(n)]
    columns = [tuple(range(j, m*n, m)) for j in range(m)]
    return rows + columns


def partition_value(w, n):
    """Independent search of nonempty proper sides of the two line sets."""
    a, b = sum(w[:n]), sum(w[n:])
    return max(min(a, b, t, a+b-t)
               for bits in product((0, 1), repeat=len(w))
               if len(set(bits[:n])) == len(set(bits[n:])) == 2
               for t in [sum(x*y for x, y in zip(bits, w))])


def audit(n, m, q):
    colors = list(range(1, q+1))
    lines = masks(n, m)
    weights = [(m,)*n + (n,)*m, tuple(range(1, n+m+1))]
    # All extensions of the first blank have already been solved in this order.
    best = {}
    peak = [0, 0]
    for g in product(colors+[0], repeat=n*m):
        pins = [{g[i] for i in line} - {0} for line in lines]
        forced = [len(c) > 1 for c in pins]
        base = [sum(x for x, e in zip(w, forced) if e) for w in weights]
        if 0 in g:
            i = g.index(0)
            children = [best[g[:i]+(a,)+g[i+1:]] for a in colors]
            best[g] = tuple(map(min, zip(*children)))
        else:
            best[g] = tuple(base)
        for k, w in enumerate(weights):
            total = sum(w)
            row = sum(x for x, e in zip(w[:n], forced[:n]) if not e)
            col = total - base[k] - row
            options = [sum(x for x, s in zip(w, pins) if len(s) == 1 and a not in s)
                       for a in colors]
            gap = best[g][k] - base[k]
            assert gap == min(row, col, *options), (n, m, q, g, w, gap)
            peak[k] = max(peak[k], gap)
    assert len(best) == (q+1)**(n*m)
    assert peak[0] == n*m - (gcd(n, m) == 1 and (q == 2 or min(n, m) == 2))
    if q == 2:
        assert peak == [partition_value(w, n) for w in weights]
    print(f'{n} x {m}, {q} colors, {len(best)} patterns. Maxima {peak}')
    return len(best)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    sizes = [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3)]
    total = sum(audit(n, m, 2) for n, m in sizes)
    total += sum(audit(n, m, 3) for n, m in [(2, 2), (2, 3), (3, 3)])
    print('Total patterns', total, 'weight tests', total*2)
