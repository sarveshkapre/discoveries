"""Weighted rank audit of the Pan--Skandera--Wang map of June 2026.

Each set bit marks an entry at or below a given value cut. The low bit
is the leftmost position. Frequencies are unbounded Python integers.
"""
from collections import Counter
from math import factorial
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
import parity_bruhat as psw


def count(n):
    return factorial(n//2)*factorial(n-n//2)


def mask(w,q):
    return sum((x<=q)<<i for i,x in enumerate(w))


def explicit(n):
    tables = [Counter() for q in range(n+1)]
    for u in psw.all_A(n):
        v = psw.f_parity_coordinates(u)
        for q in range(n+1):
            tables[q][mask(u,q),mask(v,q)] += 1
    return tables


def reflect(x, width):
    return ((1<<width)-1) ^ int(format(x,'0'+str(width)+'b')[::-1],2)


def extend(n, q, rows):
    # n denotes the new length. At even n the deleted pair has to be
    # reverse-complemented before insertion. The value cut changes with it.
    m = n-1
    new = Counter()
    pairs = []
    for p in range(n//2+1,n+1):
        s = 2*p-n
        assert 1 <= s <= p and (n-s)%2 == 0
        a = (1<<(p-1))-1
        b = (1<<(s-1))-1
        first = sum(1<<j for j in range(s-1,m,2))
        assert b+3*first == (1<<m)-1
        pairs.append((a,b,first))
    for (x,y),c in rows.items():
        if n%2 == 0:
            x,y = reflect(x,m),reflect(y,m)
        for a,b,first in pairs:
            # (x & ~a) moves one place to the right. In y, suffix
            # positions of each pair advance by two and zero respectively.
            u = x+(x & ~a)
            v = (y&b) | ((y&first)<<2) | (y & (first<<1))
            new[u,v] += c
    return (q if n%2 else m-q),new


def checked(N):
    seed = explicit(4)
    stats = {n:[0,0,0,0] for n in range(4,N+1)}
    controls = {n:explicit(n) for n in range(4,min(N,11)+1)}
    done = set()
    # Each old cut has a single successor. The sole new cut is the full one.
    # Traverse one lineage at a time so at most two large layers coexist.
    roots = [(4,q,r) for q,r in enumerate(seed)]
    for n in range(5,N+1):
        ones = (1<<n)-1
        roots.append((n,n,Counter({(ones,ones):count(n)})))
    for start,q,rows in roots:
        for n in range(start,N+1):
            if n>start:
                q,rows = extend(n,q,rows)
            assert (n,q) not in done and 0 <= q <= n
            done.add((n,q))
            if n in controls:
                assert rows == controls[n][q]
            assert sum(rows.values()) == count(n)
            stats[n][0] += len(rows)
            stats[n][1] = max(stats[n][1],len(rows))
            for (u,v),c in rows.items():
                assert c>0 and max(u,v) < (1<<n)
                assert u.bit_count() == v.bit_count() == q
                x,y = u,v
                # For every r the rth set bit of u must be no later than
                # the rth set bit of v. This tests all prefix inequalities.
                while x:
                    assert (x & -x) <= (y & -y), (n,q,u,v)
                    x &= x-1
                    y &= y-1
                # Count equalities and total rank margin at nontrivial cuts.
                if 0 < q < n:
                    for j in range(1,n):
                        left = (1<<j)-1
                        diff = (u&left).bit_count() - (v&left).bit_count()
                        assert diff >= 0
                        stats[n][2] += c * (diff == 0)
                        stats[n][3] += c * diff
    assert done == {(n,q) for n in stats for q in range(n+1)}
    print("n,inputs,states,largest_layer,tight_coordinates,total_margin")
    for n,row in stats.items():
        k = n//2
        four_mean = n*k*(k+1) if n%2 else 2*k*(k*k-1)
        assert 4*row[3] == four_mean*count(n)
        print(n,count(n),*row,sep=',')


if __name__ == "__main__":
    assert __debug__
    N = int(sys.argv[1]) if len(sys.argv) == 2 else 20
    assert 4 <= N <= 20
    checked(N)
