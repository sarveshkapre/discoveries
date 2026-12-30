"""Independent integer tests for the shrinking-square theorem, Python 3.10+."""
from math import isqrt
from collections import Counter


def parts(d, bound):
    if not d:
        yield ()
    for s in range(2,min(bound,isqrt(d+1))+1):
        for tail in parts(d-s*s+1,s):
            yield (s,)+tail


def shelves(w, sides):
    """Return actual coordinates. An overflow is a failed packing attempt."""
    x = y = h = 0
    out = []
    for t in sides:
        if x+t > w:
            x = 0
            y += h
            h = 0
        h = max(h,t)
        if x+t > w or y+t > w:
            return None
        out.append((x,y,t))
        x += t
    return out


def check_grid(w, sides, out):
    assert out is not None
    assert tuple(t for x,y,t in out) == sides
    occupied = [0]*w
    for x,y,t in out:
        assert 0 <= x <= w-t and 0 <= y <= w-t
        mask = ((1 << t)-1) << x
        for j in range(y,y+t):
            assert not (mask & occupied[j])
            occupied[j] |= mask
    units = sum(w-row.bit_count() for row in occupied)
    assert units + len(sides) == w*w-sum(t*t-1 for t in sides)


def band(n, d):
    return n >= 12 and (2*d+4 <= n*n+1 or (n >= 17 and 100*(d+2) < 51*n*n))


def threshold(n):
    return (n*n+1)//2-2


def independent_counts(maxn):
    """U[s][d] counts partitions with all sides at most s. To count on
    width w, fix a largest side a. Every remaining side is at most both
    a and w-a. This never uses the row-difference formula."""
    maxd = 52*maxn*maxn//100
    U = [[1]+[0]*maxd for _ in range(2)]
    for s in range(2,maxn+1):
        row = U[-1].copy()
        cost = s*s-1
        for d in range(cost,maxd+1):
            row[d] += row[d-cost]
        U.append(row)
    def count(w,d):
        return int(not d) + sum(U[min(a,w-a)][d-a*a+1] for a in range(2,w+1) if a*a-1 <= d)
    def delta(parity,r):
        return sum(U[-1][r-2*j*(j+parity)] for j in range(isqrt(r)+1)
                   if 2*j*(j+parity) <= r)
    trials = 0
    for n in range(12,maxn+1):
        d0 = threshold(n)
        for d in range(d0,maxd+1):
            if not band(n,d):
                break
            current = count(n,d)
            old = count(n-1,d)
            assert current-old == delta(n%2,d-d0)
            if d == d0:
                assert current == old+1
            trials += 1
    for parity in [0,1]:
        print('Profile',parity, [delta(parity,r) for r in range(13)])
    print(f'Largest-side DP compared {trials} band entries through n={maxn}.')


def turned(w, sides):
    """First shelf, then pack the remainder in the rotated rectangle."""
    a, x, i = sides[0], 0, 0
    out = []
    while i < len(sides) and x + sides[i] <= w:
        s = sides[i]
        out.append((x,0,s))
        x += s
        i += 1
    x, y, width = 0, a, 0
    for s in sides[i:]:
        if y+s > w:
            x, y, width = x+width, a, 0
        if x+s > w or y+s > w:
            return None
        width = max(width,s)
        out.append((x,y,s))
        y += s
    return out


def broad(n,d):
    return n >= 240 and 75*(d+6)+50*n < 42*n*n


def five_edge(n):
    b = (n+2)//3
    c = (n-b)//2
    return (b,b,b,n-b-c,c)


def defect(xs):
    return sum(s*s-1 for s in xs)


def fronts(n,maxd):
    """Enumerate every possible first five, cutting a loop only once
    an area lower bound exceeds maxd. No formula for the minimizer used."""
    for b in range(2,n):
        for c in range(2,(n-b)//2+1):
            y = n-b-c
            if b < y:
                continue
            budget = maxd+5-b*b-y*y-c*c
            if 2*b*b > budget:
                continue
            for x in range(b,isqrt(budget//2)+1):
                for a in range(x,isqrt(budget-x*x)+1):
                    yield a,x,b,y,c


def check_second():
    for n in [360,361,362,400,401,402,420,510,511,512,600,999,1000,1001]:
        expected = five_edge(n)
        d = defect(expected)
        assert broad(n,d)
        limit = (42*n*n-50*n-1)//75-6
        all_fronts = list(fronts(n,limit))
        assert [f for f in all_fronts if defect(f) <= d] == [expected]
        if n >= 510:
            m = (n+2)//3
            assert d+2*m <= limit
            costs = sorted(defect(f)-d for f in all_fronts if defect(f) <= d+2*m)
            assert costs == ([0,2] if n%3==1 else [0])
        for f in all_fronts:
            assert sum(f[:2]) < n and sum(f[2:]) == n
            assert defect(f) + f[-1]**2-1 > limit
            check_grid(n,f,shelves(n,f))
        # Compare the additional convolution with enumerating the actual tails.
        cap = min(10,limit-d)
        tails = Counter()
        for f in all_fronts:
            for offset in range(defect(f)-d,cap+1):
                for t in parts(d+offset-defect(f),f[-1]):
                    full = f+t
                    assert defect(full) == d+offset and sum(full[2:5]) == n
                    plan = shelves(n,full) or turned(n,full)
                    check_grid(n,full,plan)
                    tails[offset] += 1
        P = [1]+[0]*cap
        for b in range(2,isqrt(cap+1)+1):
            for j in range(b*b-1,cap+1):
                P[j] += P[j-b*b+1]
        assert tails[0]==1
        for r in range(cap+1):
            assert tails[r] == sum(P[d+r-defect(f)] for f in all_fronts if defect(f) <= d+r)
        print(f'n={n}, second={d}, first={expected}, eligible fronts={len(all_fronts)}, '
              'corrections:',[tails[i] for i in range(cap+1)])
    w = 419
    xs = (180,120,120,100,100,100)+(20,)*16
    assert 25*sum(t*t for t in xs) <= 14*w*w
    assert broad(w+1,defect(xs))
    assert shelves(w,xs) is None
    check_grid(w,xs,turned(w,xs))
    print('Side 419. Horizontal shelves failed. Verified rotated placement of all 22 squares.')
    # Beyond the area restriction, six squares need not fit even
    # though the two tests hold. Badger's L6 test detects this.
    xs = (14,13,10,9,8,7)
    assert sum(xs[:2]) == sum(xs[2:5]) == 27
    assert xs[1]+xs[4]+xs[5] == 28
    assert 25*sum(t*t for t in xs) > 14*27**2


def main():
    if not __debug__:
        raise RuntimeError("Use the interpreter without -O.")
    # First three shelf heads. Test strictness separately at the boundary.
    for n in range(7,14):
        def extra(p,q):
            return max(q*q-1,((2*q-1)*(n-p-q)+1)//2,6 if n-p-q >= 3 else 0)
        values = [(a*a+b*b+c*c-3+extra(a,b)+extra(b,c)
                   +max(0,(3*(n-c)*(n-a-b-c)+3)//4),a,b,c)
                  for a in range(2,n) for b in range(2,min(a+1,n-a)) for c in range(2,b+1)]
        estimate = min(values)[0]
        assert estimate >= threshold(n) + int(n >= 12)
        print(n,len(values),estimate,threshold(n))
    trials = Counter()
    for n in range(7,22):
        d0 = threshold(n)
        for d in range(d0+1+n*n//100):
            if d >= d0 and not band(n,d):
                break
            for xs in parts(d,n):
                trials['lists'] += 1
                for width in (n-1,n):
                    fits = sum(xs[:2]) <= width
                    if d < d0:
                        assert fits
                    if fits:
                        check_grid(width,xs,shelves(width,xs))
                        trials['verified_placements'] += 1
                    else:
                        assert len(xs) >= 2 and xs[0]+xs[1] > width
                        trials['pair_obstructions'] += 1
        pair = ((n+1)//2,n//2)
        assert sum(x*x-1 for x in pair) == d0
        assert sum(pair) == n
        check_grid(n,pair,shelves(n,pair))
    print('Complete enumeration n=7..21:',dict(trials))
    example = (5,)+(2,)*7
    check_grid(9,example,shelves(9,example))
    assert sum(t*t for t in example) > 25+(9-5)**2
    assert sum(t*t-1 for t in example)==45
    small = (2,)*10
    check_grid(8,small,shelves(8,small))
    assert len(small) > (7//2)**2 and sum(small[:2]) <= 7
    assert sum(x*x-1 for x in small)==threshold(8) and not band(8,threshold(8))
    for n in (32,33):
        lost = []
        for b in range(2,n//2+1):
            d = threshold(n)+8
            assert band(n,d)
            rest = d-((n-b)**2+b*b-2)
            if rest >= 0:
                for tail in parts(rest,b):
                    xs = (n-b,b)+tail
                    check_grid(n,xs,shelves(n,xs))
                    lost.append(xs)
        print(f'n={n}, r=8, lost lists:',lost)
    independent_counts(128)
    check_second()


if __name__ == '__main__':
    main()
