"""Independent checks and figure data for the balanced-election paper.

Python 3.10+ standard library. No external input other than the Lean source.
Every certificate entry is regenerated and tested. The short exhaustive
tests are separate from the asymptotic proof.
"""
from math import isqrt
from pathlib import Path
import re
from collections import Counter


def optimize_by_score(n, k):
    """Minimize cost at every possible score. Try every vote count."""
    d, r = divmod(n, k)
    scores = {0: 0}
    for size in [d] * (k-r) + [d+1] * r:
        next_scores = {}
        for j, c in scores.items():
            for vote in range(size+1):
                value = j + (2*vote > size) - (2*vote < size)
                next_scores[value] = min(next_scores.get(value, n+1), c+vote)
        scores = next_scores
    return min(c for j, c in scores.items() if j > 0)


def by_ties(n, k):
    """All possible tie counts, then buy the cheapest strict majorities."""
    d, r = divmod(n, k)
    small = k-r
    even = small if d % 2 == 0 else r
    ans = n
    for t in range(min(k-1, even) + 1):
        w = (k-t)//2 + 1
        # Only even-sized districts can tie. When d is even, a strict
        # majority costs the same on either size. When d is odd, the
        # cheaper small districts are still available.
        ans = min(ans, t*((d+1)//2) + w*(d//2+1) + (max(0, w-small) if d % 2 else 0))
    return ans


def fixed(n, k):
    """The rule in Pontus von Brömssen's OEIS A380378."""
    d, r = divmod(n, k)
    draw = int(k % 2 == 0 and (d % 2 == 0 or r > 0))
    wins = k//2+1-draw
    return wins*(d//2+1) + (d%2)*max(0, wins-k+r) + draw*((d+1)//2)


def row(n, k):
    """The compact fixed-district formula proved in ElectionRows."""
    d, r = divmod(n, k)
    b = (d//2 + 1) * (k//2 + 1)
    return b + max(0, r-k//2) if d%2 else b - int(k%2 == 0)


def generate():
    """Regenerate the finite list in the order specified in the article."""
    s = 343
    while s < 131072:
        options = []
        for v in range(1, isqrt(s)+1):
            q = (s+2*v)//(4*v-1)
            for u in (q, q+1):
                c = 4*u*v-u-2*v
                m = u*v+max(0,s-c)
                if (u*v > 0 and c >= 0 and c-u < s <= c+u
                        and max(0, 4*m-s-1)**2 < 4*s):
                    options.append((c,u,v))
        c,u,v = max(options)
        yield u,v
        s = max(s,c)+1


def verify(rows):
    s = 343
    up = []
    for u,v in rows:
        c = 4*u*v-u-2*v
        if min(u,v) < 1 or c < 0 or not (c-u < s <= c+u):
            raise ValueError((s,u,v))
        if c < s:
            up.append((s,u,v))
        if max(0,4*(u*v+max(s-c,0))-s-1)**2 >= 4*s:
            raise ValueError((s,u,v,'cost'))
        s = max(s,c)+1
    if s < 131072:
        raise ValueError('gap in coverage')
    return s-1, up


def short_search(n):
    """Nearest squares at each admissible half-sum. Constant work per x
    in an integer arithmetic model with square roots."""
    assert n >= 343
    z = isqrt(2*n)
    end = z+10+4*isqrt(4*z+3) if z >= 512 else 2*z
    X = 2*n+1
    best = None
    for x in range(z,end+1):
        low,high,step = ((x+1)%4,x-3,4) if x%2 else (1,x-1,2)
        h = isqrt(max(0,x*x-X))
        t0 = low+step*((h-low)//step)
        for t in {max(low,min(high,t0)),max(low,min(high,t0+step))}:
            if (x+1-t)%4:
                t = -t
            u,v = (x+1+t)//2,(x+1-t)//4
            assert u > 0 and v > 0 and u+2*v == x+1 and u-2*v == t
            c = 4*u*v-u-2*v
            votes = u*v + max(n-c,0)
            delta = x*x-t*t-X
            assert 2*(4*votes-n-1) == 2*x+max(delta,-3*delta)
            trial = votes,u,v,c
            best = trial if best is None else min(best,trial)
    votes,u,v,c = best
    assert c-u < n <= c+u
    return best

def by_product(n):
    """For fixed v the objective decreases up to capacity, then increases.
    v>n cannot help because a single district costs at most n."""
    best = n
    for v in range(1,n+1):
        q = (n+2*v)//(4*v-1)
        for u in {max(1,q),q+1}:
            best = min(best,u*v+max(0,n+u+2*v-4*u*v))
    return best


def main():
    if not __debug__:
        raise RuntimeError("Use the interpreter without -O.")
    source = Path(__file__).resolve().parents[1]/'proofs'/'A380383.lean'
    body = source.read_text().split('private def witnesses :',1)[1].split(']',1)[0]
    rows = [tuple(map(int,x)) for x in re.findall(r'\((\d+), (\d+)\)',body)]
    assert rows == list(generate())
    end,up = verify(rows)
    assert (len(rows),end,len(up)) == (1341,131152,9)
    print(f'Certificate: {len(rows)} intervals, 343 through {end}.')
    print('Enlargements (start, u, v):', up)
    for bad in [[(0,0)] + rows[1:],rows[:-1],rows[1:]]:
        try:
            verify(bad)
        except ValueError:
            continue
        raise AssertionError("accepted a deliberately corrupted list")
    print('Invalid certificate tests passed (zero pair, missing last, missing first).')
    even,contacts,near = [],[],Counter()
    previous = 0
    for n in range(1,2501):
        costs = [fixed(n,k) for k in range(1,n+1)]
        assert costs == [row(n,k) for k in range(1,n+1)]
        if n <= 500:
            assert costs == [by_ties(n,k) for k in range(1,n+1)]
        if n <= 65:
            assert costs == [optimize_by_score(n,k) for k in range(1,n+1)]
        a = min(costs)
        assert a == min(costs[::2]) == by_product(n)
        assert a-previous in (0,1)
        previous = a
        if n >= 343:
            assert short_search(n)[0] == a
        kstar = [k for k,c in enumerate(costs,1) if c == a]
        if n in (341,342,343,364):
            print(f'n={n}, votes={a}, district counts={kstar}')
        if a in costs[1::2]:
            even.append(n)
        t = 4*a-n-1
        assert t > 0 and t*t >= 2*n+1
        if t*t == 2*n+1:
            contacts.append(n)
        z = isqrt(2*n)
        if z >= 27:
            for D in range(max(0,t-z),z+1):
                near[z,D] += 1
    for (z,D),c in near.items():
        assert c <= (isqrt(3*z*D)+1)*(2*D+1)
    assert contacts == [8*v*v-4*v for v in range(1,100) if 8*v*v-4*v <= 2500]
    assert even[-1] == 342
    body = source.with_name('EvenList.lean').read_text().split('def listed : List ℕ := [',1)[1].split(']',1)[0]
    assert even == [int(x) for x in body.split(',')]
    assert len(even) == len(set(even)) == 43
    print('Compact row formula verified through 2500. All 43 electorates match EvenList.lean.')
    print('Odd optimum, unrestricted product and unit steps checked for every n from 1 to 2500.')
    print('Fixed-count costs through n=2500. All tie counts through 500. Score DP through 65.')
    for n in (131071,131072,131073,10**6):
        trial = short_search(n)
        assert trial[0] == min(fixed(n,k) for k in range(1,n+1))
        print(n, 'verified vs all k:',trial)
    for n in (10**9,10**12,10**15,10**18):
        print(n,'short search (votes, u, v, capacity):',short_search(n))
    print('Contacts through 2500:', contacts)
    print('Last even optimum through 2500:', even[-1])


if __name__ == "__main__":
    main()
