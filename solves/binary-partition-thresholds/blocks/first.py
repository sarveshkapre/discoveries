"""Read a pair of binary words with coefficients of degree at most e.
Usage: python3 -IB first.py COLORS EXPONENT [RESIDUE].
First occurrence or None. Python 3.9+ standard library.
"""
from math import comb
from functools import lru_cache
import sys
@lru_cache(maxsize=1024)
def factor(e,t,b):
    N=1<<e; d=e-1
    q=[sum(comb(t+d,j)*2**j*(-1)**(t+d-j+i)*comb(d-j,i) for j in range(d-i+1))%N for i in range(d+1)]
    if b:q=[(x-y)%N for x,y in zip(q+[0],[0]+q)]
    return tuple(q)
def first(c,e,r=0):
    if c<1 or e<1 or not 0<=r<(1<<e): raise ValueError("c,e positive and residue in range required")
    if e==1: return 0 if r else (c+1)&-(c+1)
    N=1<<e;m=N//2; u=c+1
    level={tuple(comb(e-2,i)*(-1)**i%N for i in range(e-1)):0}
    old=set(); weight=1
    while level:
        hits=[n for P,n in level.items() if P[0]==r]
        if hits:return min(hits)
        if u==0:old.update(level)
        q=factor(e,(c-u//2)%m,u%2)
        nxt={}
        for P,n in level.items():
            val=[0]*(len(P)+len(q)-1)
            for i,x in enumerate(P):
                for j,y in enumerate(q):
                    val[i+j]+=x*y
            for b in (0,1):
                T=tuple(a%N for a in val[b::2])
                if T not in old:
                    z=n+b*weight
                    if T not in nxt or z<nxt[T]:nxt[T]=z
        level=nxt; weight*=2;u//=2
    return None
if __name__=='__main__':
    if not 3<=len(sys.argv)<=4:raise SystemExit(__doc__)
    print(first(*map(int,sys.argv[1:])))
