"""Exact integer checks for the h=30n+28 exchange for 1 <= s <= 2."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import runpy

if not __debug__:
    raise RuntimeError("Assertions must remain enabled.")

N = 3
H = (30,28)
ROWS = [
    [(30,29)],
    [(0,1),(30,28)],
    [(15,15),(15,14),(15,14)],
    [(25,24),(5,5),(5,4),(20,19)],
    [(24,24),(18,17),(6,6),(8,8),(16,14)],
    [(0,0),(1,2),(10,12),(17,18),(8,6),(12,12)]]
OLD5 = [(5,6),(5,5),(5,4),(20,19)]
OLD6 = [(1,4),(23,23),(7,6),(6,4),(16,15)]


def restrict(lo,hi,a,b):
    """Intersect [lo,hi] over integers with an+b <= 0."""
    if a>0:
        c=(-b)//a
        hi=c if hi is None else min(hi,c)
    if a<0:
        lo=max(lo,-(b//a))
    if a==0 and b>0:
        return (1,0)
    return lo,hi


def put(lo,hi,s,subsets,v):
    """Add a determined coordinate to all signed mass constraints."""
    a,b=v
    extra=[]
    for x,y in subsets:
        u,t=x+a,y+b
        lo,hi=restrict(lo,hi,u-30,t-28)
        lo,hi=restrict(lo,hi,-u-30,-t-28+s)
        if hi is not None and lo>hi:
            return None
        extra.append((u,t))
    return lo,hi,subsets+extra


def add(*ps):
    return [sum(p[i] for p in ps if i<len(p)) for i in range(max(map(len,ps)))]


def scale(k,p):
    return [k*x for x in p]


def mul(p,q):
    a=[0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            a[i+j]+=v*w
    return a


def linear(pair):
    a,b=pair
    return [a*N+b,a]


def evaluate(row,weights):
    return add(*(mul(linear(pair),w) for pair,w in zip(row,weights,strict=True)))


def weights():
    w=[[1]]
    for row in ROWS:
        w.append(evaluate(row,w))
    return w


W=weights()


def explore(v,lo,hi,s,subsets,counts):
    counts[len(v)]+=1
    if len(v)==1:
        out=put(lo,hi,s,subsets,v[0])
        if out is not None:
            raise ValueError((out[0],s,out[2]))
        return
    i=len(v)-1
    row=ROWS[i-1]
    expr=evaluate(v[:-1],W[:i])
    num_lo=add(expr,scale(-1,mul(linear(H),W[i-1])))
    num_hi=add(expr,mul(linear((30,28-s)),W[i-1]))
    assert min(W[i])>0
    lower=min(-((-a)//b) for a,b in zip(num_lo,W[i],strict=True))
    upper=max(a//b for a,b in zip(num_hi,W[i],strict=True))
    for k in range(lower,upper+1):
        # z_i = v_i + k. Only lower coordinates remain to be changed.
        out=put(lo,hi,s,subsets,(v[i][0],v[i][1]+k))
        if out is None:
            continue
        t=[(x-k*u,y-k*w) for (x,y),(u,w) in zip(v[:-1],row)]
        explore(t,out[0],out[1],s,out[2],counts)


def admissible(d):
    row=ROWS[d-2]
    a,b=row[-1]
    assert len(row)==d-1 and a>=10 and 3*(a*N+b)>30*N+28
    assert all(c>=0 and c*N+t>=0 for c,t in row)
    counts=[0]*d
    for s in (1,2):
        v=[(s*c,s*t) for c,t in row]
        explore(v,N,None,s,[(0,0)],counts)
    return counts[1:]


def falling(p,k):
    out=[F(1)]
    for j in range(k):
        out=mul(out,scale(F(1,j+1),add(p,[-j])))
    return out


def packing(i,p,q):
    u=[falling(p,k) for k in range(i+1)]
    v=[falling(q,k) for k in range(i+1)]
    return add(*(scale(comb(i,j)*comb(i-j,k),mul(u[j],v[k]))
                 for j in range(i+1) for k in range(i-j+1)))


def power(a,k):
    f=[1]
    for _ in range(k):
        f=mul(f,a)
    return f


def positive(f):
    assert min(f)>=0 and f[0]>0, f


def endpoints():
    g=W[:4]
    g.append(evaluate(OLD5,g))
    g.append(evaluate(OLD6,g))
    g.append(mul(linear((11,11)),g[5]))
    p=linear((15,14))
    L=packing(8,p,p)
    M=packing(9,add(p,[-4]),p)
    A,B,C=[add(x,[1]) for x in W[4:]]
    a,b,c=[add(x,[1]) for x in g[4:]]
    D=add(A,scale(-1,a))
    E=add(b,scale(-1,B))
    J=add(C,scale(-1,c))
    for x in (a,b,c,D,E,J,L,M,add(c,scale(-1,b))):
        positive(x)
    for s in (1,2):
        terms=[(E,[1]),(scale(-1,mul(D,power(b,s+1))),power(a,s+1)),
              (scale(-1,mul(J,power(b,s+1))),power(c,s+1)),
              (scale(-1,mul(linear(H),power(b,s+1))),mul(L,power(c,s-1))),
              (scale(F(-4,3),mul(linear(H),power(b,s+1))),mul(M,power(c,s-1)))]
        num=[0]
        den=[1]
        for x,y in terms:
            positive(y)
            num=add(mul(num,y),mul(x,den))
            den=mul(den,y)
        positive(num)
        print(f"s={s}, numerator degree {len(num)-1}, normalized slack at n=3 "
              f"> {1000*num[0]//(den[0]*E[0])-1}/1000 of sixth-term gain bound")


def first_three():
    root=Path(__file__).resolve().parent
    tail=runpy.run_path(str(root/"check.py"))["tail"]
    rows=[r for r in json.loads((root/"finite.json").read_text()) if r[0] in (28,58,88)]
    assert [r[0] for r in rows]==[28,58,88]
    for h,w,v,g in rows:
        assert w[:5]==v[:5] and len(w)==len(v)==8
        a,b,c=[x+1 for x in w[5:]]
        A,B,C=[x+1 for x in v[5:]]
        assert A>a and B<b<c<C
        T=tail(h,w,g)
        for s in (1,2):
            loss=((A-a)*F(b,a)**(s+1)+(C-c)*F(b,c)**(s+1)
                  +b*b*T*F(b,c)**(s-1))
            assert loss<b-B
        print(f"h={h} endpoint inequalities verified, conditional on finite coverage")


if __name__=="__main__":
    for d in range(2,8):
        print("position",d,"surviving states by dimension",admissible(d))
    endpoints()
    first_three()
