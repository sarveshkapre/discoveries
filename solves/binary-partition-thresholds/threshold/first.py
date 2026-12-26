"""Decide an arbitrary residue, returning the first witness or None.
The color parameter is c >= 1. The modulus is 2**e, e >= 1.
No cutoff is guessed. Memory and time can grow very rapidly with e.
"""
from math import comb
from functools import lru_cache
import sys

def first(c, e, r=0):
    if min(c,e)<1 or not 0 <= r < 1<<e:
        raise ValueError("Require c,e >= 1 and 0 <= r < 2**e")
    N=1<<e
    m=N//2
    u=c//m+1
    h=m-c%m

    @lru_cache(None)
    def factor(b):
        j=h+m*b
        return [(-1)**i*comb(j,i)%N for i in range(j+1)]

    @lru_cache(None)
    def split(P,b):
        q=factor(b)
        out=[0]*(len(P)+len(q)-1) if P else []
        for i,x in enumerate(P):
            for j,y in enumerate(q):
                out[i+j]=(out[i+j]+x*y)%N
        def trim(a):
            while a and not a[-1]:
                a.pop()
            return tuple(a)
        return trim(out[::2]),trim(out[1::2])

    level={(1,):0}
    prior=set()
    weight=1
    while level:
        hits=[v for P,v in level.items() if (P[0] if P else 0)==r]
        if hits:
            return min(hits)
        if u==0:
            prior.update(level)
        nxt={}
        for P,a in level.items():
            for d,Q in enumerate(split(P,u%2)):
                if Q not in prior:
                    index=a+weight*d
                    nxt[Q]=min(index,nxt.get(Q,index))
        level=nxt
        weight*=2
        u//=2
    return None

if __name__=='__main__':
    if not 3<=len(sys.argv)<=4:raise SystemExit("Usage: python3 first.py COLORS EXPONENT [RESIDUE]")
    print(first(*map(int,sys.argv[1:])))
