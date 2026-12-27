"""Exact checks on parent lists and on sets of vertices. No simulation.

Work with unordered rooted trees, represented recursively as sorted tuples.
Retain the multiplicities of all histories. To compute the free score, list
all connected induced subgraphs by deleting one leaf at a time, and forget
the root of each by minimizing over all possible choices of it. Separately
compute scores with and without the root constraint by dynamic programming.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial


def shape(parents):
    """Tree on 0,...,n-1, where the i-th entry is the parent of i+1."""
    rows = [[] for _ in range(len(parents)+1)]
    for i in reversed(range(1, len(rows))):
        rows[parents[i-1]].append(tuple(sorted(rows[i])))
    return tuple(sorted(rows[0]))


def histories(n):
    return Counter(map(shape, product(*(range(i) for i in range(1,n)))))


@cache
def size(t):
    return 1+sum(map(size,t))


def without(t, i):
    return t[:i]+t[i+1:]


@cache
def at_each_root(t):
    """Choose every possible vertex, even when some give the same shape."""
    rows = []
    def visit(subtree, parent):
        v = len(rows)
        rows.append([])
        if parent is not None:
            rows[v].append(parent)
            rows[parent].append(v)
        for child in subtree:
            visit(child, v)
    visit(t, None)
    def orient(x, previous):
        return tuple(sorted(orient(y,x) for y in rows[x] if y != previous))
    return frozenset(orient(v,None) for v in range(len(rows)))


@cache
def trimmed(t):
    """Delete one nonroot leaf in every possible way."""
    out = set()
    for i,x in enumerate(t):
        rest = without(t,i)
        if x == ():
            out.add(rest)
        for child in trimmed(x):
            out.add(tuple(sorted((*rest,child))))
    return out


@cache
def subsets(t):
    """Both kinds of connected sets, coded as integers for cheap intersection."""
    a = {code(t)}
    b = {code(min(at_each_root(t)))}
    for u in trimmed(t):
        c,d = subsets(u)
        a.update(c)
        b.update(d)
    if len(t)==1:
        b.update(subsets(t[0])[1])  # Only the free score may delete the original root.
    return frozenset(a),frozenset(b)


codes = {}
orders = []


def code(t):
    if t not in codes:
        codes[t] = len(orders)
        orders.append(size(t))
    return codes[t]


def intersection(a,b):
    return max(map(orders.__getitem__, a & b))


@cache
def rooted(t,u):
    if not t or not u:
        return 1
    v = rooted(t[1:],u)
    for j,y in enumerate(u):
        v = max(v,rooted(t[0],y)+rooted(t[1:],without(u,j)))
    return v


@cache
def free(t,u):
    """Alternative free solver via all possible roots in the two full trees."""
    return max(rooted(x,y) for x in at_each_root(t) for y in at_each_root(u))


@cache
def first_walk(t,u):
    return rooted(t,u)+max((first_walk(t,x) for x in u),default=0)


@cache
def upper(t,u):
    return first_walk(t,u)+max((upper(x,u) for x in t),default=0)


def mark_check(n, hist):
    counts = Counter()
    for t,c in hist[n].items():
        for j,x in enumerate(t):
            counts[x,without(t,j)]+=c
    ref = {}
    for i in range(1,n):
        for x,a in hist[i].items():
            for y,b in hist[n-i].items():
                ref[x,y] = comb(n-1,i)*a*b
    assert counts == ref
    return len(ref)


def moments(counts):
    total = sum(counts.values())
    avg = Fraction(sum(a*b for a,b in counts.items()), total)
    var = Fraction(sum(a*a*b for a,b in counts.items()), total)-avg**2
    return avg,var


def census(hist):
    cases = 0
    for n,h in hist.items():
        assert sum(h.values()) == factorial(n-1)
        r,x = Counter(),Counter()
        for t,a in h.items():
            left,both = subsets(t)
            for u,b in h.items():
                right,also = subsets(u)
                y = intersection(left,right)
                z = intersection(both,also)
                assert 1 <= y <= z <= n
                if n <= 8:
                    assert rooted(t,u) == y
                    assert free(t,u) == z
                    assert upper(t,u) >= z
                r[y]+=a*b
                x[z]+=a*b
                cases+=1
        assert sum(r.values()) == sum(x.values()) == factorial(n-1)**2
        if n==3:
            assert r == {2:2,3:2} and x == {3:4}
        if n==4:
            assert x == {3:16,4:20}
        print(f"{n} vertices, {len(h)} shapes, {sum(r.values()):,} ordered histories")
        for name,arr in (("R",r),("X",x)):
            mu,v = moments(arr)
            print(f"  {name} mean {mu}, variance {v}, counts {sorted(arr.items())}")
    return cases


def check():
    hist = {n:histories(n) for n in range(1,10)}
    assert tuple(map(len,hist.values()))==(1,1,2,4,9,20,48,115,286)
    marks = sum(mark_check(n,hist) for n in hist)
    print(census(hist),"ordered shape pairs.")
    print(marks,"possible pairs of marked branch and remainder.")
    # A wrong null model, taking shapes uniformly, already fails for four vertices.
    assert len(set(hist[4].values()))>1
    # Root matching fails to find all three vertices in this example.
    star,chain = ((),()),(((),),)
    assert rooted(star,chain)==2 < free(star,chain)==3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
