#!/usr/bin/env python3
"""Exact auxiliary polynomials for missing-cell exclusion. Rebuild with Python alone."""
from fractions import Fraction as F
from math import gcd,lcm,factorial,comb
import json
import sys
from hashlib import sha256
from pathlib import Path

RATIOS={5:[(1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4)],6:[(1,2),(1,5),(1,10),(2,5)]}
def mul(a,b,r):
    c=[F(0)]*r
    for i,x in enumerate(a[:r]):
        if x:
            for j,y in enumerate(b[:r-i]):
                if y:c[i+j]+=x*y
    return c

def powers(a,k,r):
    p=[[F(1)]+[F(0)]*(r-1)]
    for _ in range(k):p.append(mul(p[-1],a,r))
    return p

def inv(a,r):
    b=[1/a[0]]
    for n in range(1,r):b.append(-sum(a[i]*b[n-i] for i in range(1,n+1))/a[0])
    return b

def poly(k):
    p=[1]
    for i in range(1,k+1):
        q=[0]*(len(p)+1)
        for j,c in enumerate(p):q[j]+=i*c;q[j+1]+=c
        p=q
    return p

def root_series(P,i,r):
    C=[sum(P[h]*comb(h,j)*(-i)**(h-j) for h in range(j,len(P))) for j in range(len(P))]
    assert C[0]==0 and C[1]
    u=[F(0)]*r
    for n in range(1,r):
        ps=powers(u,len(P)-1,n+1)
        u[n]=(F(n==1)-sum(C[j]*ps[j][n] for j in range(2,len(P))))/C[1]
    u[0]=F(-i)
    return u

def lagrange(P,i,r):
    k=len(P)-1
    X=root_series(P,i,r)
    ps=powers(X,k,r)
    A=[sum(h*P[h]*ps[h-1][u] for h in range(1,k+1)) for u in range(r)]
    IA=inv(A,r)
    return [mul([sum(P[h]*ps[h-1-v][u] for h in range(v+1,k+1)) for u in range(r)],IA,r) for v in range(k)]

def rootfloor(N,k):
    x=1<<((N.bit_length()+k-1)//k)
    while True:
        y=((k-1)*x+N//x**(k-1))//k
        if y>=x:break
        x=y
    while x**k>N:x-=1
    while (x+1)**k<=N:x+=1
    assert x**k<=N<(x+1)**k
    return x

def integerize(seq):
    D=lcm(*(x.denominator for x in seq))
    vals=[int(x*D) for x in seq];g=gcd(*vals)
    assert g>0
    return [v//g for v in vals]

def nullvector(rows):
    # Primitive integer row operations. Choose the first free column.
    A=[row[:] for row in rows]
    pivots=[]
    for j in range(len(A[0])):
        r=len(pivots)
        pivot=next((k for k in range(r,len(A)) if A[k][j]),None)
        if pivot is None:
            x=[F(0)]*len(A[0])
            x[j]=F(1)
            for i in reversed(range(r)):
                k=pivots[i]
                x[k]=-sum(a*b for a,b in zip(A[i],x))/A[i][k]
            assert all(not sum(a*b for a,b in zip(row,x)) for row in rows)
            return integerize(x)
        pivots.append(j)
        A[r],A[pivot]=A[pivot],A[r]
        for i in range(r+1,len(A)):
            if not A[i][j]:continue
            z=[a*A[r][j]-b*A[i][j] for a,b in zip(A[i],A[r])]
            d=gcd(*z) or 1
            A[i]=[a//d for a in z]
    raise ArithmeticError("no free column")

def main():
    if len(sys.argv)!=2:
        raise SystemExit('Pass a new scratch directory as the only argument.')
    folder=Path(sys.argv[1])
    folder.mkdir()
    out=[]
    for k,ratios in RATIOS.items():
        P=poly(k);r=k*(k-1)//2+1
        E=[lagrange(P,i,r) for i in range(1,k+1)]
        for a,b in ratios:
            c=F(b,a)
            EE=[[[x*c**u for u,x in enumerate(v)] for v in ej] for ej in E]
            max_digits=0
            for i in range(k):
                for j in range(k):
                    es={(v,w):mul(E[i][v],EE[j][w],r) for v in range(k) for w in range(k)}
                    M=[list(reversed(es[v,w])) for v in range(k) for w in range(k) if v+w>=k]
                    assert len(M)==r-1
                    rows=[integerize(row) if any(row) else [0]*r for row in M]
                    h=nullvector(rows)
                    raw=[(u,v,w,z) for (v,w),e in es.items() for u,z in enumerate(mul(h,e,r)) if z]
                    co=integerize([z for u,v,w,z in raw]);terms=[[u,v,w,z] for (u,v,w,_),z in zip(raw,co)]
                    deg=max(k*u+v+w for u,v,w,z in terms)
                    assert deg<=k*r-1
                    B=sum(abs(z)*sum(P)**u for u,v,w,z in terms)
                    lead=[sum(z for u,v,w,z in terms if w==ww and k*u+v+w==deg) for ww in range(k)]
                    assert any(lead)
                    T=10**100
                    A=rootfloor(b*T**k//a,k)
                    assert a*A**k<b*T**k<a*(A+1)**k
                    lo=sum(z*F((A if z>=0 else A+1)**w,T**w) for w,z in enumerate(lead))
                    hi=sum(z*F((A+1 if z>=0 else A)**w,T**w) for w,z in enumerate(lead))
                    if lo>0:lower=lo
                    elif hi<0:lower=-hi
                    else:raise RuntimeError('need tighter root bracket')
                    K=factorial(k-1);C=(a*K)**(r*(r-1)//2)
                    bound=max(k, (B*(2*b)**(k-1)*(1+k*(k-1))//lower)+1, C*B*(2*b)**(k-1)*K**r)
                    bound=int(bound)
                    max_digits=max(max_digits,len(str(bound)))
                    out.append(dict(k=k,a=a,b=b,i=i+1,j=j+1,r=r,h=h,terms=terms,bound=str(bound),root_lower=str(A),root_den=str(T)))
            print(k,a,b,'max digits',max_digits,flush=True)
    content=(json.dumps(out,separators=(',',':'))+'\n').encode('ascii')
    h=sha256(content).hexdigest()
    print('Regenerated',len(out),'polynomials.',h)
    if h!='6643d27880f4325bdad600c1b99d3c8ce276c9321b53a235444e6d800a808aec':raise ArithmeticError('unexpected certificate')
    with (folder/'transport_certificate.json').open('xb') as stream:
        stream.write(content)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    main()
