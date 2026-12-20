"""Finite examples for the interval argument in the section on multiplicities.

Only the Python standard library is needed. The proof does not rely on these
examples. The small orders test the interval argument even where the general
sufficient lower bound on h would not apply. We use the actual maximum copy
count floor(h*w[-1]/x) at each trial.
"""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import runpy

exact = runpy.run_path(str(Path(__file__).with_name("check-fourth.py")))["exact"]


def digits(x, w):
    d = []
    for wi in reversed(w):
        q, x = divmod(x, wi)
        d.append(q)
    assert x == 0
    return tuple(reversed(d))


def intervals(n, weights, places):
    """All ways to make n. Fix the counts above m and vary the count of m."""
    if len(weights) == 2:
        m = weights[1]
        # u copies of m and n - m*u ones use n - (m-1)*u places.
        low = max(0, -((places-n)//(m-1)))
        high = n//m
        if low <= high:
            yield low, high, n, ()
        return
    top, second = weights[-1], weights[-2]
    start = max(0, -((places*second-n)//(top-second)))
    for t in range(start, 1+min(n//top, places)):
        for lo, hi, r, fixed in intervals(n-t*top, weights[:-1], places-t):
            yield lo, hi, r, fixed+(t,)


def carry(z, s, y, old):
    """Recover the integer carries by eliminating coordinates downwards."""
    v = [a-s*b for a,b in zip(z,y,strict=True)]
    c = []
    for j in range(len(v)-1, 0, -1):
        e = v[j]
        c.append(e)
        for i,u in enumerate(old[j]):
            v[i] += e*u
    assert v[0] == 0
    return tuple(reversed(c))


def check(h, g, w, x, reference, report):
    m = w[1]
    old = [()] + [digits(w[i], w[:i]) for i in range(1,len(w))]
    y = digits(x, w)
    assert 0 < y[-1] and w[-1] < x
    # Direct enumeration over all unordered sums, with zeros for padding.
    counts = Counter(map(sum, combinations_with_replacement((0,)+w+(x,), h)))
    assert counts.total() == comb(h+len(w)+1, len(w)+1)
    found = False
    for n, anchor in reference.items():
        types = set()
        ends = []
        total = 0
        for lo,hi,r,fixed in intervals(n, w+(x,), h):
            s = fixed[-1]
            assert s <= h*w[-1]//x
            cc = []
            for u in (lo,hi):
                row = (r-m*u,u)+fixed[:-1]
                z = tuple(a-b for a,b in zip(anchor,row,strict=True))
                cc.append(carry(z,s,y,old))
                ends.append((s,z))
            assert cc[0][1:] == cc[1][1:]
            assert cc[0][0]-cc[1][0] == hi-lo
            kind = (s,)+cc[0][1:]
            assert kind not in types
            types.add(kind)
            total += hi-lo+1
            if kind == (0,)*(len(w)-1):
                assert cc[1][0] <= 0 <= cc[0][0]
            report["intervals"] += 1
            report["interiors"] += max(0, hi-lo-1)
        assert total == counts[n]
        b = tuple(map(max, zip(*(z for s,z in ends))))
        assert all(sum(b)-sum(z)+s <= h for s,z in ends)
        if total > g:
            assert any(s > 0 for s,z in ends)
            found = True
        report["anchored totals"] += 1
    # After removal of common copies of x, an obstruction has an old row.
    assert found == (max(counts.values()) > g)
    report["trials"] += 1
    report["forbidden"] += found
    return found


def main():
    stats = Counter()
    for g in range(1,7):
        for h in sorted({max(3,g*g),max(4,g*g+1)}):
            weights = exact(h,g)
            for d in range(2, 5 if g<=4 else 4):
                w = weights[:d]
                reference = {}
                for row in combinations_with_replacement((0,)+w, h):
                    reference[sum(row)] = tuple(row.count(u) for u in w)
                trials = {w[-1]+1,h*w[-1]//2+1,h*w[-1]+1}
                if d < 4:
                    trials.update({weights[d]-1,weights[d]})
                for x in sorted(trials):
                    if x <= w[-1]:
                        continue
                    fails = check(h,g,w,x,reference,stats)
                    if d < 4 and x <= weights[d]:
                        assert fails == (x < weights[d])
    assert stats["interiors"] and 0 < stats["forbidden"] < stats["trials"]
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    main()
