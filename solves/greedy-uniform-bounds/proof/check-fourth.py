"""Independent finite check of the first four terms in the bounded rule.

Run with Python 3.10 or newer. Integers only. This checks examples, and is
not a premise of the proof. Each test counts all old representations by
sweeping intervals of possible numbers of ones. No case formulas for the
obstructions from the manuscript are used.
"""
from collections import Counter
from bisect import bisect_left
from math import comb


def intervals(weights, places, g):
    changes = Counter()

    def visit(i, value, left):
        if i == 0:
            changes[value] += 1
            changes[value + left + 1] -= 1
            return
        for k in range(left + 1):
            visit(i-1, value + k*weights[i], left-k)

    assert weights[0] == 1
    visit(len(weights)-1, 0, places)
    layers = [([], []) for _ in range(g)]
    active = 0
    for x in sorted(changes):
        later = active + changes[x]
        assert 0 <= later <= g
        for level in range(active, later):
            layers[level][0].append(x)
        for level in range(later, active):
            layers[level][1].append(x-1)
        active = later
    assert active == 0
    assert sum(b-a+1 for lo, hi in layers for a, b in zip(lo, hi, strict=True)) == comb(places+len(weights),len(weights))
    return layers


def forbidden_intervals(h, g, weights):
    old = intervals(weights, h, g)
    new = intervals(weights, h-1, g)

    def left_endpoint(x):
        # j old ways and at least g+1-j ways with one new term.
        # Each pair of intervals [a,b] and [u,v] forbids [a-v,b-u].
        left = x+1
        for (lo, hi), (starts, ends) in zip(old, reversed(new), strict=True):
            for u, v in zip(starts, ends, strict=True):
                k = bisect_left(hi, x+u)
                if k == len(hi):
                    break
                left = min(left, lo[k]-v)
        return left

    return left_endpoint


def check_step(h, g, weights, candidate):
    assert candidate > weights[-1] and 2*candidate > h * weights[-1]
    left_endpoint = forbidden_intervals(h,g,weights)
    # At the proposed value two copies already exceed every old sum.
    assert left_endpoint(candidate) > candidate, (h, g, weights, candidate)
    x = candidate-1
    while x > weights[-1]:
        lower = left_endpoint(x)
        assert lower <= x, (h, g, weights, x)
        x = lower-1


def start(g):
    if g==1:
        return 1
    return g*(g-1+g%2)+1


def fourth(h, g):
    assert g >= 1 and h >= max(1,g*(g-1))
    m = h//g + 1
    a = g*m - h
    w = (h-g-a+2)*m+a
    q = (h+1)//2
    x = q*w + (h-q-g+1)*m + max(1, ((g+1)//2)*m-q)
    return 1, m, w, x


def exact(h,g):
    assert h>g*(g-1)
    one,m,w,x=fourth(h,g)
    if g%2 and g>1 and h in (g*(g-1)+1, g*g):
        x-=(m-2)
    return one,m,w,x


def verify(h, g):
    w = exact(h,g)
    # At the second step a sum of value gm has g+1 ways if gm<=h.
    assert g*w[1]>h>=g*(w[1]-1)
    for j in (2,3):
        check_step(h,g,w[:j],w[j])
    if g==1:
        assert 2*w[3] == ((h+1)**3 if h%2 else (h+1)*(h*h+h+2))
    if g==2:
        assert w[3] == ((h+1)//2)*w[2]+(h//2)**2


def check_boundary(g):
    h = g*(g-1)
    _, m, W, X = fourth(h,g)
    actual = W+1
    assert g*m>h>=g*(m-1)
    check_step(h,g,(1,m),actual)
    if g==2:
        assert h==2 and X==3
    elif g%2==0:
        assert forbidden_intervals(h,g,(1,m,actual))(X)<=X
    else:
        for j in (h+1,g*g):
            _,q,v,y=exact(j,g)
            assert fourth(j,g)[3]-y==q-2>0


def direct_small(h, g):
    """An unrelated enumeration of multisets, including the ones with many copies of x."""
    def ok(w):
        ways = Counter()

        def enumerate_sums(left, first, total):
            ways[total] += 1
            if ways[total]>g:
                return False
            return left==0 or all(enumerate_sums(left-1,j,total+w[j])
                                  for j in range(first,len(w)))
        return enumerate_sums(h,0,0)
    weights = []
    for x in range(1,1+exact(h,g)[-1]):
        if ok(weights+[x]):
            weights.append(x)
        if len(weights)==4:
            break
    assert tuple(weights)==exact(h,g), (h,g,weights)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    count = small = 0
    for g in range(1,13):
        H=start(g)
        orders = set(range(H,H+4*g)) | {13*g+2*g*g,17*g+2*g*g+1}
        orders.update(range(g*(g-1)+1,H))
        if g<=8:
            orders.update(range(2*g*g,2*g*g+4*g))
        for h in sorted(orders):
            verify(h,g)
            if h<=10:
                direct_small(h,g)
                small += 1
        if g>1:
            check_boundary(g)
        count += len(orders)
        print("g =",g, "orders", len(orders), "passed",flush=True)
    print("Verified", count, "orders, with the third- and fourth-term boundaries for g = 2 through 12.")
    print("Direct multiset check:",small,"of the above pairs.")
