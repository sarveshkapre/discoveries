"""Independent exhaustive test of the finite graph construction.

A label names a one-time random field symbol. Versions 0, 1 and 2 denote
different multiples of its secret polynomial evaluation. The checks below
do not use conditional Shannon inequalities or assume a known graph.
"""
from collections import Counter
from itertools import combinations
import sys


def incidence(packets):
    holders = {}
    for v, packet in enumerate(packets):
        for label in packet:
            holders.setdefault(label, set()).add(v)
    return holders


def check(packets, adj, h, n):
    """Check every edge and nonedge, and the induction hypotheses on live vertices."""
    use = incidence(packets)
    k = len(adj)
    for i, row in enumerate(adj):
        assert len(packets[i]) <= 4*h - 1
        for j in range(i):
            different = sum(packets[i][x] != packets[j][x] for x in packets[i] & packets[j].keys())
            assert different >= 2*h if j in row else different == 0
        if k == n or len(row) == 2:
            continue
        private = sum(use[x] == {i} for x in packets[i])
        if not row:
            assert private >= 4*h-k
        else:
            a, = row
            available = sum(use[x] == {i, a} and packets[i][x] != packets[a][x] for x in packets[i])
            assert private >= 2*h+1-k
            if len(adj[a]) == 1:
                assert available >= 2*h
            else:
                assert private >= 2*h+2-k and available >= h
        for j in range(i):
            if len(adj[j]) == 2 or j in row:
                continue
            overlap = row & adj[j]
            assert any(use[x] == {i, j} | overlap and packets[i][x] == packets[j][x]
                       and all(packets[a][x] != packets[i][x] for a in overlap)
                       for x in packets[i] & packets[j].keys()), (adj, i, j)


def arrive(packets, adj, ends, h, n, features):
    """Issue one packet from the old prefix, with no access to a future step."""
    v = len(adj)
    use = incidence(packets)
    new = {}
    def take(i, count, private, reverse):
        choices = [x for x in packets[i] if x not in new and
                   (use[x] == {i} if private else
                    (use[x] == {i} | adj[i] and len(adj[i]) == 1 and
                     all(packets[a][x] != packets[i][x] for a in adj[i])))]
        assert len(choices) >= count, (n, adj, ends, i, count, private, len(choices))
        for x in choices[:count]:
            new[x] = 1 - packets[i][x] if reverse else packets[i][x]
    def serve(i, count):
        if not adj[i]:
            take(i, count, True, True)
        else:
            take(i, count-h, True, True)
            take(i, h, False, True)

    if len(ends) == 2:
        i, j = ends
        if j in adj[i]:
            features['triangle'] += 1
            for x in sorted(packets[i].keys() & packets[j].keys()):
                if use[x] == {i, j} and packets[i][x] != packets[j][x]:
                    new[x] = 2
                    if len(new) == 2*h:
                        break
            assert len(new) == 2*h
        else:
            common = adj[i] & adj[j]
            features['square' if common else 'shared pair'] += 1
            x = min(x for x in packets[i].keys() & packets[j].keys()
                    if use[x] == {i, j} | common and packets[i][x] == packets[j][x]
                    and all(packets[a][x] != packets[i][x] for a in common))
            new[x] = 1 - packets[i][x]
            for i in ends:
                serve(i, 2*h-1)
    elif ends:
        i, = ends
        if v+1 == n and adj[i]:
            # A terminal endpoint may have only h−1 private slots.
            free = sum(use[x] == {i} for x in packets[i])
            features['last extension'] += 1
            take(i, min(free, 2*h), True, True)
            take(i, 2*h-len(new), False, True)
        else:
            serve(i, 2*h)
    if v+1 < n and len(ends) < 2:
        for a, row in enumerate(adj):
            if len(row) < 2 and a not in ends and row.isdisjoint(ends):
                take(a, 1, True, False)
        for j in range(4*h-1-len(new)):
            new[v, j] = 0
    return new


def enumerate_orders(n):
    """Each ordered simple graph is generated once by its unique last report."""
    h = n-3
    features = Counter()
    def visit(packets, adj):
        check(packets, adj, h, n)
        v = len(adj)
        if v == n:
            return 1
        active = [i for i, row in enumerate(adj) if len(row)<2]
        total = 0
        for k in range(3):
            for ends in combinations(active, k):
                new = arrive(packets, adj, ends, h, n, features)
                after = [a | {v} if i in ends else a for i, a in enumerate(adj)] + [set(ends)]
                total += visit(packets+[new], after)
        return total
    total = visit([], [])
    # Count independently by taking the component at the first vertex.
    from math import comb, factorial
    counts = [1]
    for k in range(1, n+1):
        counts.append(counts[-1] + sum(comb(k-1, j-1) * counts[k-j] *
            (factorial(j)//2 + (factorial(j-1)//2 if j >= 3 else 0))
            for j in range(2, k+1)))
    assert counts[n] == total
    print(n, total, dict(features), flush=True)


if __name__ == '__main__':
    for n in range(5, int(sys.argv[1]) + 1 if len(sys.argv)>1 else 8):
        enumerate_orders(n)
