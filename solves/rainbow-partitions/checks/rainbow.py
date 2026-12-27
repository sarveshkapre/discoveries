"""Exact checks for the rainbow partition theorem, Python 3.10+.
No data files, packages, floating point, or online access are needed.
The computations check finite implications, not the combinatorial lemmas.
"""
from fractions import Fraction as F
from math import comb as C, isqrt


def small_orders(r):
    # A relabelled copy of EVERY intersecting family is retained. Ties may
    # give several copies of the same isomorphism class, which does no harm.
    W = (1 << r) - 1
    singles, pairs, triples = [[i for i in range(1, W) if i.bit_count() == j]
                               for j in (1, 2, 3)]

    def rename(family):
        deg = {x: sum(1 for t in family if t & x) for x in singles}
        def key(x):
            return deg[x], sum(deg[y] for t in family if t & x for y in singles if t & y)
        names = {x: 1 << j for j, x in enumerate(sorted(singles, key=key))}
        return tuple(sorted(sum(names[x] for x in singles if x & t) for t in family))

    def classes(family):
        color = {a: a for a in singles + pairs}
        def identify(a, b):
            i, j = color[a], color[b]
            for z in color:
                if color[z] == i:
                    color[z] = j
        for t in family:
            for a in singles + pairs:
                if a & t == a:
                    identify(a, t ^ a)
                if not a & t and (r == 6 or a in pairs):
                    identify(a, W ^ t ^ a)
        s = len({color[x] for x in singles})
        return s, len(set(color.values())) - s

    families = {()}
    maxima, counts = [], []
    while families:
        h = len(maxima)
        bounds = {classes(family) for family in families}
        maxima.append(max(s+p for s, p in bounds))
        counts.append(len(families))
        if h == 1:
            assert max(p for s, p in bounds) == (9 if r == 6 else 15)
        if h == 2:
            assert max(p for s, p in bounds) == (5 if r == 6 else 10)
        families = {rename(fam+(t,)) for fam in families for t in triples
                    if t not in fam and all(t & u for u in fam)}
    assert all(h+maxima[h] <= (11 if r == 6 else 17) for h in range(3, len(maxima)))
    print(r, 'relabelled family counts', *counts)
    print(r, 'maximum numbers of classes', *maxima)


def cyclic(m):
    value = 0
    for p in range(2, m+1):
        while m % p == 0:
            m //= p
            value += 1 if p <= 3 else 2
    return value


def colex(n, p, step=-1):
    """Shift the lower indices of the binomial representation by step."""
    answer = 0
    while n:
        assert p >= 1
        z = p
        while C(z+1, p) <= n:
            z += 1
        n -= C(z, p)
        answer += C(z, p+step)
        p -= 1
    return answer


def initial(r):
    k, m = r//2, (r+1)//2
    B = C(r-1, k-1)
    n = C(r, k-1)
    # The entries cost[d] are rational upper bounds, before multiplication
    # by the number of available complementary pairs of smaller size d.
    cost = [F(0)] * (k+1)
    w = [F(C(r, a), n) for a in range(k)] + [F(1)]
    for a in range(1, k+1):
        for j in range(a, k+1):
            weight = 2*B*w[a]*w[j]
            if j >= 2*a:
                d = j-a
                cost[d] = max(cost[d], weight / (C(r, d)*C(r-d, a)))
            if 2*a+j <= r:
                d = min(a+j, r-a-j)
                cost[d] = max(cost[d], weight / (C(r, d)*C(a+j, a)))
    Z = sum(cost[d] * (C(r, d) // (2 if 2*d == r else 1)) for d in range(1, k+1))
    u, v = F(2*B, n), F(2*k, r)
    return (B*(1-v)+Z-u*cyclic(m)) // (u-v-F(1,16*k))


def medium(r, d):
    k, m, b = r//2, (r+1)//2, r//3
    B = C(r-1, k-1)
    H = B-d
    empty = C(r, k)-H-(H if k == m else colex(H, m))
    T, P = colex(empty, m, 1), colex(d, m, 1)
    assert T >= P
    return P+(T-P)*C(r, b)//C(r, k-1) if b > m//2 else P


def spectral(r, d, a):
    k, m = r//2, (r+1)//2
    y = F(d, C(r-1, k-1))
    L = F(a*(a-1)*m*(m-1), k*(k-1)*(r-a)*(r-a-1))
    if m > k:
        L *= F(r-2, r)
    return 1-y, y*(1-y)*L


def passes(r, d, a, count, error):
    u, v = spectral(r, d, a)
    x = F(count, C(r, a))
    return u*x <= error or (u*x-error)**2 <= v*x*(1-x)


def small(r, d, a):
    k, m = r//2, (r+1)//2
    n = C(r, a)
    e = F(1, C(m+a, a)) if 2*a <= k else 0
    if m > k and 2*a <= m:
        e += F(m, k*C(k+a, a))
    u, v = spectral(r, d, a)
    if e >= u:
        return n
    # Largest x satisfying u*x <= e + sqrt(v*x*(1-x)).
    # For x >= e/u use the larger root of the resulting quadratic.
    A, B = u*u+v, 2*u*e+v
    z = (B*B-4*A*e*e)*(n/(2*A))**2
    bound = min(n, int(n*B/(2*A)) + isqrt(z.numerator//z.denominator) + 1)
    if not passes(r,d,a,bound,e):
        bound -= 1
    assert passes(r,d,a,bound,e)
    assert bound == n or not passes(r,d,a,bound+1,e)
    return bound

def nine():
    assert medium(9,39) == 35
    assert 7697+2*36+18*35 < 298*29
    checked = 0
    for d in range(5,29):
        H = 56-d
        for s in range(1,10):
            for p in range(37):
                g = d+2-s-p
                if g < 0 or g > medium(9,d) or (g > 0 and d < 6):
                    continue
                if not passes(9,d,3,g,0):
                    continue
                i = 36-p-colex(g,3)
                j = 84-g-max(0,(s+1)*H-126)
                if min(i,j) < 0:
                    continue
                checked += 1
                assert not passes(9,d,2,p,F(4*i+3*j,3024))
    assert checked == 915
    return 4


def eleven():
    assert small(11,19,3) == 7
    for s, j2, row in [(1,330,(48,119,190)), (2,219,(67,137,207)), (3,28,(152,220,290))]:
        assert j2 == min(330, 792-(s+1)*191)
        for ps, i2 in enumerate(row,6):
            assert not passes(11,19,2,ps-s,F(5*(i2-1)+4*j2,23100))
    for g, j3 in [(6,105),(7,136)]:
        assert not passes(11,19,3,g,F(3*(j3-1),23100))
    # Consequently s+p+g <= 12, so d <= 10+P. Iterate this last bound.
    assert [medium(11,d) for d in (19,13,12)] == [3,2,1]
    return 11


def finish(r, d):
    k, m, h = r//2, (r+1)//2, ((r+1)//2)//2
    B = C(r-1, k-1)
    x = m + ((m+1)*(16*k-1)-1)//(16*r)
    if r*d > k*C(x,m):
        return False
    missing = d
    if r % 2:
        if k*r*d <= C(r-3,k):
            missing = k*d
        elif r <= 17:
            missing = d+max(s for s in range(B*m//r+1) if colex(s,k)-s <= min(d, B-(r*s+m-1)//m))
        else:
            return False
    if 7*missing >= B:
        return False
    for a in range(1,h+1):
        if k == m:
            if missing >= C(2*k-a-1, k-a):
                return False
        else:
            if missing >= C(2*k-a, k-a):
                return False
            completions = C(2*k-2,k-2) if a == 1 else C(2*k-a-1, m-a)
            if missing >= completions:
                return False
    return True


def check(r):
    k, m = r//2, (r+1)//2
    start = d = initial(r)
    assert 0 <= d < C(r-1,k-1)
    steps = 0
    while not finish(r,d):
        before = d
        if r == 9:
            assert d <= 39
            d = nine()
        elif r == 11 and d <= 19:
            d = eleven()
        else:
            d = medium(r,d)+sum(small(r,d,a) for a in range(1, m//2+1))-cyclic(m)+d//(16*k)
        steps += 1
        assert 0 <= d < before and steps <= 100, (r,d,start,steps)
    print(r, start, d, steps)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    small_orders(6)
    small_orders(7)
    print('r initial_bound final_bound iterations')
    for r in range(8,128):
        check(r)
