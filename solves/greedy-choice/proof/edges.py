"""Replay cover.py checking all crossing edges by independent integer rank."""
import sys
from pathlib import Path
from functools import lru_cache
from itertools import combinations
sys.path.insert(0,str(Path(__file__).resolve().parent))
import cover as c

class Poly(list):
    def __init__(self,points,rows):
        super().__init__(points)
        self.rows=rows
@lru_cache(maxsize=100000)
def rank(rows):
    basis={}
    for v in rows:
        v=v[:-1]
        for j in range(len(v)):
            if v[j]:
                if j in basis:
                    b=basis[j]
                    v=tuple(b[j]*x-v[j]*y for x,y in zip(v,b,strict=True))
                else:
                    basis[j]=v
                    break
    return len(basis)
def boundaries(d,j,a,b):
    z=tuple(int(i==j) for i in range(d))
    return [z+(-a,),z+(-b,)]
box0,cut0,times0=c.box,c.cut,c.times_interval
counts=[0,0]
def box(a,b):
    return Poly(box0(a,b),sum((boundaries(len(a),i,x,y) for i,(x,y) in enumerate(zip(a,b,strict=True))),[]))
def times(V):
    n=len(V[0][0])
    return Poly(times0(V),[r[:-1]+(0,r[-1]) for r in V.rows]+boundaries(n,n-1,0,24))
def cut(V,row):
    W=cut0(V,row)
    if not V or W is V:return W
    points={v for v,_ in V}
    s={v:sum(a*b for a,b in zip(v,row,strict=True))for v in points}
    exact={v for v in points if s[v]<=0}
    active={v:{j for j,r in enumerate(V.rows)if not sum(a*b for a,b in zip(v,r,strict=True))}for v in points}
    for v in points:
        if s[v]>=0:continue
        for w in points:
            if s[w]<=0:continue
            ix=active[v]&active[w]
            if len(ix)<len(v)-2:continue
            if rank(tuple(V.rows[j]for j in sorted(ix)))!=len(v)-2:continue
            counts[1]+=1
            exact.add(c.primitive(tuple(s[w]*x-s[v]*y for x,y in zip(v,w,strict=True))))
    counts[0]+=1
    assert exact=={v for v,_ in W}
    return Poly(W,V.rows+[row])
if __name__=='__main__':
    c.box,c.cut,c.times_interval=box,cut,times
    c.main()
    print('Cuts and crossing edges checked by rank',*counts)
