"""Check split-field face certificates using integers and exact rational sums.

Python 3.9+. A certificate specifies a chart, never the intersections.
Reconstruct every crossing from alternating endpoints. A bad denominator
rejects the certificate. Optimization flags do not suppress any checks.
"""
import csv
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
import sys

def require(truth, details):
    if not truth:
        raise ValueError(details)

@lru_cache(maxsize=12)
def chart(N, p, w):
    require(2 < p <= 1_500_000_000 and all(p % d for d in range(2, isqrt(p)+1)), ("prime", N,p))
    require(1 < w < p and pow(w,N,p) == 1, ("root", N,p,w))
    powers = [pow(w,i,p) for i in range(N)]
    require(len(set(powers)) == N, ("root order", N,p,w))
    # Reverse the two coordinates relative to the generator.
    V = [(powers[-i],powers[i]) for i in range(N)]
    # Work in doubled coordinates throughout.
    mids = [(x+u,y+v) for (x,y),(u,v) in zip(V, V[1:]+V[:1])]
    pts = [(2*x,2*y) for x,y in V]
    # Each entry is the line ax + by + c = 0 together with an axis flag.
    lines = [[] for _ in pts]
    for i,(x,y) in enumerate(pts):
        for j,(u,v) in enumerate(mids):
            a,b = (y-v)%p, (u-x)%p
            lines[i].append((a,b,(-a*x-b*y)%p, (j-i)%N==N//2))
    return mids, lines

def cells(N, t, p, w):
    mids, lines = chart(N,p,w)
    # Target starts at (2,2), ends at the midpoint of side t.
    dx,dy = mids[t][0]-2, mids[t][1]-2
    hits = {}
    for i in range(1,N):
        # Only opposite open arcs can cross. Neither incident side
        # can lie in this range.
        js = range(t+1,N) if i<=t else range(t)
        for j in js:
            a,b,c,axis = lines[i][j]
            if t==N//2 and axis:
                continue
            denominator = (a*dx+b*dy)%p
            if denominator == 0:
                raise ValueError(("singular", N,t,i,j))
            key = (-(2*(a+b)+c) * pow(denominator,-1,p))%p
            hits[key] = hits.get(key,0)+1
    return Counter(hits.values())

def certify(rows, first, last):
    for N in range(first,last+1,2):
        n=N//2
        total = Q(0)
        incidences = N-1
        for t in range(1,N-1):
            row = next(rows, None)
            require(row is not None and len(row)==6, ("missing row",N,t))
            size,index,p,w,s,b = map(int,row)
            require((size,index)==(N,t), ("index",N,t))
            tally = cells(N,t,p,w)
            require(dict(tally)=={k:v for k,v in ((1,s),(2,b)) if v}, ("buckets",N,t))
            total += sum(c*Q(j,j+1) for j,c in tally.items())
            incidences += sum(k*v for k,v in tally.items())
        require(incidences == 2*comb(N,3), ("pair count",N))
        lower = 1 + N*(N-2) + N-1 + N*total
        upper = 1 + N*(N-2) + N*comb(N,3) - comb(N-1,2) - N*n*(n-1)
        require(lower==upper and 3*upper==n*N*(4*n*n-3*n+5), ("gap",N,lower,upper))
        print(N,upper,flush=True)
    require(next(rows,None) is None,"trailing rows")

def verify(filename, first, last):
    require(3<=first<=last<=1001 and first%2==last%2==1,"bad range")
    with open(filename, newline="", encoding="ascii") as file:
        rows=csv.reader(file)
        require(next(rows,None)==["N","t","p","w","singletons","pairs"],"header")
        certify(rows,first,last)

if __name__ == "__main__":
    if len(sys.argv)==1:
        verify(Path(__file__).with_name("charts.csv"),3,255)
    elif len(sys.argv)==4:
        verify(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
    else:
        raise SystemExit("usage: python3 verify.py [FILE FIRST LAST]")
