"""Independent small checks for the adaptive upper bounds. No external packages."""
from collections import Counter
from itertools import product, permutations, combinations
from math import factorial, perm
from fractions import Fraction as F
from random import Random

def stars(f):
    # f[v] == v indicates no outgoing edge.
    tails = {i for i, j in enumerate(f) if i != j}
    edges = len(tails)
    keep = set()
    while tails:
        internal = {f[i] for i in tails}
        core = tails & internal
        leaf = tails - core
        targets = {f[i] for i in core}
        if internal - targets:
            c = min(internal - targets)
        elif leaf:
            c = f[min(leaf)]
        else:
            c = min(internal)
        take = {i for i in leaf if f[i] == c}
        if not take:
            take = {i for i in tails if f[i] == c}
        assert take
        cut = take | {c}
        rest = {i for i in tails - cut if f[i] not in cut}
        assert len(tails) - len(rest) <= len(take) + 2
        keep.update(take)
        tails = rest
    centers = {f[i] for i in keep}
    assert not keep & centers and edges <= len(keep) + 2 * len(centers)

def count_stars(h):
    # Check the weighted bound before summing the exponential series.
    # The values 1,2,... play the role of exp(theta times score).
    n = len(h)
    weight = {(d, y, z): (1 + (d + 3*y + z*z) % 4)
              for d, y, z in product(range(n), repeat=3)
              if h[y][d] != d and y != z and (y + z + d) % 5}
    totals = Counter()
    for x in permutations(range(n)):
        target = [h[y][i] for i, y in enumerate(x)]
        live = {i: weight[i, y, x[target[i]]] for i, y in enumerate(x)
                if (i, y, x[target[i]]) in weight}
        for k in range(1, len(live)+1):
            for sel in combinations(live, k):
                centers = {target[i] for i in sel}
                if centers.intersection(sel):
                    continue
                w = 1
                for i in sel:
                    w *= live[i]
                totals[len(centers), k] += w
    for (s, k), num in totals.items():
        # Sum over ordered marked edges and all compositions of k-s.
        moments = [F(sum(t**r for t in weight.values()), factorial(r-1))
                   for r in range(1, k+1)]
        a = [F(1)] + [F(0)]*k
        for _ in range(s):
            a = [sum((a[j-r]*moments[r-1] for r in range(1, j+1)), F(0))
                 for j in range(k+1)]
        assert F(num, factorial(n)) <= a[k] / (factorial(s)*perm(n, 2*s))
    return len(totals)

def pair_test(n, rand):
    # Test row cancellation and the exact action of the pair operator.
    X = list(permutations(range(n)))
    f = [rand.randrange(-20, 21) for _ in X]
    offset = sum(f)
    f = [x*len(X) - offset for x in f]
    one = Counter()
    for x, value in zip(X, f):
        for i, y in enumerate(x):
            one[i, y] += value
    # Centered remainder multiplied by n*(n-2)! for integrality.
    g = [n*factorial(n-2)*value - sum(one[i, y] for i, y in enumerate(x))
         for x, value in zip(X, f)]
    I = list(permutations(range(n), 2))
    pairs = list(combinations(range(n), 2))
    def pair(values):
        b = Counter()
        for x, value in zip(X, values):
            for i, j in I:
                b[i, j, x[i], x[j]] += value
        return b
    b = pair(g)
    assert all(sum(b[i,j,y,z] for j in range(n) if j != i) == 0
               for i in range(n) for y,z in I)
    w = [sum(b[i,j,x[i],x[j]] for i,j in pairs) for x in X]
    c = pair(w)
    for i,j in I:
        for y,z in I:
            u = b[i,j,y,z]
            assert c[i,j,y,z] == factorial(n-4) * (n*(n-3)*u + u + b[i,j,z,y])
    assert (n-3)*sum(a*d for a,d in zip(g,w)) <= (n-1)*factorial(n-2)*sum(a*a for a in g)
    # A pivot with w(0)=0, so its conditional second moment is simple.
    labels = [0]+[2*i-n for i in range(1,n)]
    val = [labels[x[0]] for x in X]
    power = sum(a*a for a in val)
    shift = [sum(labels[x[0]] for i in range(1,n) if x[i]==n-i) for x in X]
    assert (n-1)*sum(a*d for a,d in zip(val,shift)) == power*(n-2)
    assert (n-1)*sum(a*a for a in shift) == power*(2*n-5)
    return len(X)

if __name__ == '__main__':
    for n in range(1, 8):
        for f in product(range(n), repeat=n):
            stars(f)
        print('Directed graphs', n, n**n, flush=True)
    R = Random(19018)
    # All possible selectors at three addresses, and larger structured samples.
    selectors = list(product(permutations(range(3)), repeat=3))
    for n in range(4, 8):
        selectors.append([[(i+y)%n for i in range(n)] for y in range(n)])
        selectors.append([[(i^1) if (i^1)<n else i for i in range(n)]]*n)
        for _ in range(4):
            selectors.append([R.sample(range(n), n) for _ in range(n)])
    print('Weighted checks', len(selectors), sum(map(count_stars, selectors)))
    for n in range(4, 9):
        print('Pair and pivot checks', n, pair_test(n,R), flush=True)
