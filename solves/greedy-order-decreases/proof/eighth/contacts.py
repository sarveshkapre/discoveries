"""Recover the constant digits from the slopes and the lower digits."""
from pathlib import Path
from itertools import product
from functools import lru_cache
from fractions import Fraction as Q
from math import lcm
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import data8

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def moves(v,w,t):
    return tuple(x+t*y for x,y in zip(v,w,strict=True))

def contacts(A,L):
    # Each level descends through one coordinate. Check every possible carry.
    d=len(L)
    def step(i,z,p,q,c):
        if i<0:
            assert (p==0)!=(q==0)
            v=tuple(int(x>0) if p==0 else -int(x<0) for x in z)
            assert dot(v,z)==600
            assert z.count(0)<=1
            choices=[(s,c,v)]
            if 0 in z:
                t=tuple(w if x else (1 if p==0 else -1) for w,x in zip(v,z,strict=True))
                choices.append((s,c,t))
            yield choices
            return
        a=A[i][i]
        assert a>0
        for j in range(-((p-z[i])//a),(q+z[i])//a+1):
            tail=tuple(x-j*y for x,y in zip(z[:i+1],A[i],strict=True))+z[i+1:]
            yield from step(i-1,tail,p-max(0,tail[i]),q+min(0,tail[i]),(j,)+c)
    for s in range(1,600//L[-1]+1):
        yield from step(d-2,tuple(s*x for x in L),600-s*L[-1],600,())

def rhs(r,A,cs):
    b=[]
    for s,c,v in cs:
        term=0
        for i,k in enumerate(c,1):
            term+=k*(v[i]-dot(A[i-1],v[:i]))
        b.append(1+(r-(0 if v[-1] else s)-term)//s)
    return tuple(b)

def lex(x):
    return x[::-1]

def inverse(V):
    n=len(V)
    M=[[Q(x) for x in row]+[Q(i==j) for j in range(n)] for i,row in enumerate(V)]
    for i in range(n):
        j=next((j for j in range(i,n) if M[j][i]),None)
        if j is None:
            return
        M[i],M[j]=M[j],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for k in range(n):
            if k!=i:
                M[k]=moves(M[k],M[i],-M[k][i])
    inv=[row[n:] for row in M]
    m=lcm(*(x.denominator for r in inv for x in r))
    cols=tuple(tuple(int(m*x) for x in col) for col in zip(*inv,strict=True))
    assert all(dot(a,b)==m*(i==j) for i,a in enumerate(V) for j,b in enumerate(cols))
    if not all(lex(col)>(0,)*n for col in cols):
        return
    return m,cols

def eighth_table():
    prev=data8.previous
    text=prev.PAPER.read_text(encoding="ascii")
    block,= [s for s in text.split(r"\begin{table}")[1:]
             if r"\label{eightslopes}" in s.split(r"\end{table}")[0]]
    out={}
    for line in block.split(r"\hline")[2].splitlines():
        if "&" not in line:
            continue
        cells=line.strip().removesuffix(r"\\").split("&")
        keys,v=map(prev.cell,cells)
        assert len(v)==7
        for r in keys:
            assert r not in out
            out[r]=v[::-1]
    assert set(out)==set(range(30))
    return out

L8=eighth_table()

def slopes(r):
    u,v=data8.previous.SLOPES[r%30]
    return ((600,),(0,600),(300,300,300),
            (500 if r%2 else 100,100,100,400),
            scale(20,u[::-1]),scale(2,v[::-1]),L8[r%30])

def scale(k,row):
    return tuple(k*x for x in row)

@lru_cache(maxsize=None)
def minimizer(cs):
    """One conjunction. Use the first d rows, except for the eighth position
    with eight contacts, where row 7 is the additional inequality.
    """
    normals=tuple(v for s,c,v in cs)
    d=len(normals[0])
    assert len(cs) in (d,d+1)
    extra=len(cs)==8
    idx=(*range(d-1),7) if extra else tuple(range(d))
    m,U=inverse([normals[i] for i in idx])
    zero=(0,)*d
    lam=zero
    if extra:
        lam=tuple(dot(normals[6],col)//m for col in U)
        assert all(dot(normals[6],col)==m*t for col,t in zip(U,lam,strict=True))
        assert set(lam)=={-1,0,1}
        cheapest=min((u for u,t in zip(U,lam,strict=True) if t==1),key=lex)
    # State = (Ue modulo m, lambda.e). Keep the least Ue in each state.
    states={(zero,0):zero}
    for col,t in zip(U,lam,strict=True):
        out={}
        for (_,level),value in states.items():
            for j in range(m):
                z=moves(value,col,j)
                sig=tuple(x%m for x in z),level+t*j
                if sig not in out or lex(z)<lex(out[sig]):
                    out[sig]=z
        states=out

    def solve(b):
        selected=tuple(b[i] for i in idx)
        base=zero
        for f,col in zip(selected,U,strict=True):
            base=moves(base,col,f)
        residue=tuple(-x%m for x in base)
        optimal=[]
        for (rem,level),adj in states.items():
            if rem!=residue:
                continue
            y=tuple(x//m for x in moves(base,adj,1))
            if extra:
                lack=b[6]-dot(lam,selected)-level
                if lack>0:
                    y=moves(y,cheapest,(lack+m-1)//m)
            optimal.append(y)
        win=min(optimal,key=lex)
        # Includes the omitted last test for the tied seventh-term case.
        assert all(dot(v,win)>=a for v,a in zip(normals,b,strict=True))
        return win
    return solve,m

@lru_cache(maxsize=None)
def systems(F):
    return tuple(product(*contacts(F[:-1],F[-1])))

def recover(h,details=None):
    M=(h+1)//2
    A=[(h+1,),(1,h),(M+1-h%2,M-h%2,M)]
    F=slopes(h)
    for d in range(4,8):
        options=[]
        for cs in systems(F[:d]):
            solve,m=minimizer(cs)
            b=rhs(h,A,cs)
            y=solve(b)
            options.append(y)
            if details is not None:
                details.add((d+1,len(cs),len(systems(F[:d])),m))
        A.append(min(options,key=lex))
    return tuple(A)

def verify():
    details=set()
    for r in range(600):
        A=recover(r,details)
        assert A==tuple(tuple(a for m,a in row) for row in data8.affine_rows(r)[1:])
        F=slopes(r)
        assert F==tuple(tuple(m for m,a in row) for row in data8.affine_rows(r)[1:])
        assert recover(r+600)==tuple(moves(y,s,1) for y,s in zip(A,F,strict=True))
    print("Position, contacts, systems, denominator")
    for d in sorted(details):
        print(*d)
    print("All 600 classes of all four digit rows recovered from the slope tables.")

if __name__=="__main__":
    verify()
