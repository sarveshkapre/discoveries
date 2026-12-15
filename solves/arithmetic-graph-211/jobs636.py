"""Produce representatives for the three translates in a group of order 636."""
from itertools import permutations
import sys

m=53
g=636

def cases(k):
    if k==0:
        plus=lambda x,y:(x+y)%12
        images=[[i*u%12 for i in range(12)] for u in [1,5,7,11]]
    else:
        plus=lambda x,y:4*((x//4+y//4)%3)+((x^y)&3)
        images=[[4*(u*(i//4)%3)+(0,*f)[i%4] for i in range(12)]
            for u in [1,2] for f in permutations((1,2,3))]
    for s in images:
        assert sorted(s)==list(range(12))
        assert all(s[plus(i,j)]==plus(s[i],s[j]) for i in range(12) for j in range(12))
    add=lambda x,y:m*plus(x//m,y//m)+(x+y)%m
    negatives=[next(j for j in range(12) if plus(i,j)==0) for i in range(12)]
    inv=[m*negatives[i//m]+(-i)%m for i in range(g)]
    # Different base points or overall inversion leave the forbidden differences unchanged.
    def representative(d,e):
        z=add(d,inv[e])
        return min((d,e),(e,d),(inv[d],inv[e]),(inv[e],inv[d]),
                   (d,z),(z,d),(inv[d],inv[z]),(inv[z],inv[d]),
                   (e,inv[z]),(inv[z],e),(inv[e],z),(z,inv[e]))
    tr=[[m*s[i//m]+i%m for i in range(g)] for s in images]
    triples=[(d,e) for d in range(1,g) for e in range(d+1,g) if (d,e)==representative(d,e)]
    for v in range(2):
        for w in range(v,g,m):
            if any(a[w]<w for a in tr):continue
            x=0
            past=set()
            for _ in range(8):
                past.add(x)
                x=add(x,w)
            if len(past)!=8:continue
            stabilizer=[s for s in tr if s[w]==w]
            # For v=0 we could further normalize one gap mod 53. Keeping all
            # gaps in this case avoids a separate orbit computation.
            collision={add(i,inv[j]) for i in past for j in past}
            for d,e in triples:
                if d in collision or e in collision or add(d,inv[e]) in collision:continue
                if any(representative(a[d],a[e])<(d,e) for a in stabilizer):continue
                yield k,d,e,w

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    for k in [0,1]:
        for row in cases(k):
            print(*row)
