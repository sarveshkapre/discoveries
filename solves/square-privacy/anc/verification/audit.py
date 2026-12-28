"""Exact ordered-row audit independent of the earlier prefix DP. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")


def field(r, twist=False):
    """Return tables for a prime field or F_9, then its nonsquare extension."""
    R = range(r)
    if r == 9:
        # (a + b i) in F_3[i] with i^2 = -1.
        def add(x, y):
            return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)

        def mul(x, y):
            b, a = divmod(x, 3)
            d, c = divmod(y, 3)
            return (a*c - b*d) % 3 + 3 * ((b*c + a*d) % 3)
    else:
        assert r in (3, 5, 7, 11)
        def add(x, y):
            return (x + y) % r

        def mul(x, y):
            return (x * y) % r

    delta = min(set(R) - {mul(x, x) for x in R})
    V = range(r*r)
    squares = []
    for z in V:
        b, a = divmod(z, r)
        v = mul(b,b)
        if twist:
            assert r == 9
            v = mul(mul(v,v),v)
        squares.append(add(mul(a,a),mul(delta,v)) + r*mul(2,mul(a,b)))
    plus = [[add(x % r, y % r) + r * add(x // r, y // r) for y in V] for x in V]
    minus = [row.index(0) for row in plus]
    assert len(set(squares)) == (r*r+1)//2
    return V, plus, minus, squares


def views(tables, n):
    """Count moments of full rows grouped by their first n−2 entries.

    Enumerate each assignment of the first n−1 coordinates just once.
    No quadratic rank, character, projection or shift formula is used here.
    """
    V, add, neg, square = tables
    groups = Counter()
    for prefix in product(V, repeat=n-2):
        total = moment = 0
        for x in prefix:
            total = add[total][x]
            moment = add[moment][square[x]]
        row = [0]*len(V)
        for x in V:
            final = neg[add[total][x]]
            row[add[add[moment][square[x]]][square[final]]] += 1
        groups[tuple(row)] += 1
    assert sum(groups.values()) == len(V)**(n-2)
    return groups


def accepted(groups, test):
    result = Counter()
    for row, freq in groups.items():
        result[sum(row[x] for x in test)] += freq
    return result


def privacy(k, q, total, count):
    """Worst of the two likelihood ratios. Zero includes missing labels."""
    a, b = k*(count-total), (q-k)*total
    return Q(min(a,b), max(a,b)) if a*b else Q(0)


def measured(hist, q):
    total = sum(k*v for k,v in hist.items())
    count = q*sum(hist.values())
    return Q(total,count), min(privacy(k,q,total,count) for k in hist)


def nine():
    tables = field(3)
    V, add, _, square = tables
    sets = {n:views(tables,n) for n in range(2,7)}
    # An independent calculation of the limiting split. Do not assume bounds.
    target = Q(2,5)
    scores, limits, winners, balanced = [], [], [], []
    for size in range(5,9):
        for C in combinations(V,size):
            finite = [measured(accepted(groups,C),9) for groups in sets.values()]
            # The distributions for n=2,3,4,5,6 have ranks 1,1,3,4,4.
            p0 = Q(size,9)
            assert finite[1] == finite[0] and finite[-1] == finite[-2]
            assert finite[2][0] == p0 + (finite[0][0]-p0)/9
            assert finite[3][0] == p0 + (int(0 in C)-p0)/81
            local = [sum(add[u][add[z][z]] in C for z in square) for u in V]
            for n in (4,5,6):
                assert set(local) == set(accepted(sets[n], C))
            limit = min(privacy(k,9,size,9) for k in local)
            # In characteristic 3 the odd- and even-rank tails start at 4 and 5.
            score = min(limit, *(value for _,value in finite))
            limits.append(limit)
            scores.append(score)
            if size == 5:
                balanced.append(score)
            if score == target:
                winners.append(C)
            profile = size == 6 and all(k == (7 if i in C else 4)
                                        for i,k in enumerate(local))
            assert (limit == target) == profile
            assert (score == target) == (profile and 0 not in C)
    assert len(scores) == 255 and max(balanced) == Q(5,14)
    assert max(scores) == max(limits) == target and scores.count(target) == 2
    print("q=9, all 255 nonconstant rules up to label swap, n=2..6 and limit")
    print("Balanced maximum",max(balanced),"unrestricted maximum",max(scores))
    print("Limit optimizers",limits.count(target),"uniform optimizers",winners)
    return sum(9**(n-1) for n in sets)


def cases(r, limit_n, twist=False):
    V, add, neg, square = tables = field(r, twist)
    # Directly check every difference permutation. This includes the twisted map.
    for shift in V[1:]:
        assert len({add[square[add[t][shift]]][neg[square[t]]] for t in V}) == r*r
    if twist:
        assert square != field(r)[3]
        print("Second map on q=81 with a Frobenius twist, all 80 differences bijective")
    q = r*r
    char = 3 if r == 9 else r
    # Choose the first (r+1)/2 nonzero field elements. Also try a bad orientation.
    good = [x for x in V if 1 <= x//r <= (r+1)//2]
    bad = [x for x in V if x//r < (r+1)//2]
    target = Q((r-1)**2,q+1)
    lo, hi = (q-1)//2, (q+2*r-1)//2
    # Test every shift. The test is evaluated on the actual full square sum.
    for chosen in (good,bad):
        local = [sum(add[u][add[t][t]] in chosen for t in square) for u in V]
        assert local == [hi if u in chosen else lo for u in V]
        assert min(privacy(k,q,len(chosen),q) for k in local) == target
    # Audit the older, balanced theorem separately. Classify directions by
    # testing the representatives 1 + slope*i and i for square membership.
    if r % 4 == 3:
        reps = [1+r*j for j in range(r)] + [r]
        group = []
        for status in (False, True):
            group.extend([u for u in reps if (u in square) == status][::2])
        balanced = {0}
        for u in group:
            z = 0
            for _ in range(r-1):
                z = add[z][u]
                balanced.add(z)
        assert len(balanced) == (q+1)//2
        old = Q(q,r**3-r**2+r-2)
        old_p = (1-old)/(1+old)
    for n in range(2,limit_n+1):
        groups = views(tables,n)
        rank = n-1-int(n % char == 0)
        for chosen in (good,bad):
            hist = accepted(groups,chosen)
            rate, p = measured(hist,q)
            expected = Q(r+1,2*r)
            assert rate == expected + (int(0 in chosen)-expected)/r**rank
            assert set(hist) <= {lo,hi}
            if n >= 4:
                assert set(hist) == {lo,hi}
            if chosen is good:
                assert p > target
            elif n >= 4:
                assert p < target
        if r % 4 == 3:
            rate,p = measured(accepted(groups,balanced),q)
            base = Q(q+1,2*q)
            assert rate == (base if rank%2 else base + (1-base)/q**(rank//2))
            assert p >= old_p and (n != 4 or p == old_p)
            if n == 4:
                print(f"Previous balanced q={q}, n=4, exact p={p}")
        if n == 4:
            print(f"q={q}, n=2..{limit_n}, p*={target}, n=4 good/bad",
                  *(measured(accepted(groups,C),q)[1] for C in (good,bad)))
    return sum(q**(n-1) for n in range(2,limit_n+1))


if __name__ == "__main__":
    total = nine()
    for r, last in [(3,6),(5,5),(7,4),(9,4),(11,4)]:
        total += cases(r,last)
    total += cases(9,4,twist=True)
    print("Ordered row visits including the repeated q=9 suite",total)
    print("PASS")
