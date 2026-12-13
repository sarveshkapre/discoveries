"""Check the finite elimination tree from the actual three line rows.
Python 3.9+, standard library. No reliance on the case generator.
Run from any directory. An alternative anchor file is optional.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial, gcd
from pathlib import Path
import sys

stats=Counter()
def check(test,msg):
    if not test:raise ValueError(msg)

def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))

def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))

def opposite(a):
    return tuple(-x for x in a)

def unoriented(a):
    return max(a,opposite(a))

def mat(B):
    n=len(B[0])
    check(n>0 and len(B)==6 and all(len(r)==n for r in B),'shape')
    return B[:3],((0,)*n,)+B[3:5],B[5]

def matrix_polynomial(B):
    a,b,h=mat(B)
    # A polynomial is a list of (exponent vector, coefficient) pairs.
    # Keep both signs of every exponent. The columns are individually scaled.
    M=[]
    for v,w in zip(a,b):
        M.append((
            [(opposite(v),2),(minus(h,w),-1),(opposite(plus(h,w)),-1)],
            [(plus(w,h),1),(minus(w,h),1),(v,-2)],
            [(minus(v,w),1),(minus(w,v),-1)]))
    det=Counter()
    for p in permutations((0,1,2)):
        inv=sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        for (x,l),(y,m),(z,n) in product(*(M[i][p[i]] for i in range(3))):
            expo=tuple(u+v+w for u,v,w in zip(x,y,z))
            det[expo]+=(-1)**inv*l*m*n
    terms={k:v for k,v in det.items() if v}
    check(terms and sum(terms.values())==0,'unresolved determinant')
    check(all(terms.get(opposite(a))==c for a,c in terms.items()),'asymmetry')
    return terms

def restrict(B,relation):
    if not any(relation):
        return B
    # Only integers with prime factors at most 23 divide a power of 23!.
    possible=[]
    for i,x in enumerate(relation):
        v=abs(x)
        if not v:continue
        while (g:=gcd(v,factorial(23)))>1:v//=g
        if v==1:possible.append((abs(x),i))
    check(possible,('unverified division',relation))
    _,j=min(possible)
    dim=len(relation)
    cols=[]
    for i in range(dim):
        if i==j:continue
        vec=[0]*dim
        vec[j]=-relation[i]
        vec[i]=relation[j]
        check(sum(s*t for s,t in zip(vec,relation))==0,'elimination')
        cols.append(vec)
    check(cols,'zero-dimensional case')
    return tuple(tuple(sum(z*t for z,t in zip(r,c)) for c in cols) for r in B)

def tree(B,stream):
    a,b,h=mat(B)
    if not any(h):
        stats['h']+=1
        return
    for i,j in ((0,1),(0,2),(1,2)):
        if a[i]==a[j] or b[i]==b[j]:
            stats['endpoints']+=1
            return
    if any(minus(x,y) in (h,opposite(h)) for x,y in zip(a,b)):
        stats['side']+=1
        return
    axes=[i for i in range(3) if a[i]==b[i]]
    if len(axes)>1:
        stats['axes']+=1
        return
    if axes:
        i=axes[0]
        j,k=sorted({0,1,2}-{i})
        if all(minus(r[j],a[i])==minus(a[i],r[k]) for r in (a,b)):
            stats['mirror']+=1
            return
    n=len(h)
    stats['dimension '+str(n)]+=1
    det=matrix_polynomial(B)
    if n==1:
        divisor=gcd(*(row[0] for row in B))
        check(h[0] and divisor,'last coordinate')
        sizes=[]
        for a,m in det.items():
            diffs=[abs(a[0]-b[0]) for b,c in det.items() if m*c<0]
            check(diffs and all(d and d%divisor==0 for d in diffs),'last differences')
            sizes.append(max(diffs)//divisor)
        check(min(sizes)<=255,('unchecked size',B))
        stats['maximum width']=max(stats['maximum width'],min(sizes))
        return
    anchor=tuple(map(int,next(stream).split()))
    check(anchor in det,('missing term',anchor))
    eqs={unoriented(minus(anchor,b)) for b,c in det.items() if c*det[anchor]<0}
    check(eqs and all(any(e) for e in eqs),'signs')
    for eq in sorted(eqs):
        tree(restrict(B,eq),stream)

def verify(stream):
    # Order pairs by their smaller member and always put that member first.
    # Permuting 0..5 this way generates all 15 matchings exactly once.
    cases=[]
    for p in permutations(range(6)):
        if p[0]<p[2]<p[4] and all(i<j for i,j in zip(p[::2],p[1::2])):
            for signs in product((1,-1),repeat=3):
                cases.append(tuple((p[2*i],p[2*i+1],signs[i]) for i in range(3)))
    check(len(set(cases))==len(cases)==120,'pair cover')
    for case in sorted(cases,key=lambda c:tuple((j,-s) for i,j,s in c)):
        B=tuple(tuple(int(i==j) for i in range(6)) for j in range(6))
        for r,s,e in case:
            a,b,h=mat(B)
            def form(m):
                i=m//2
                j,k=(i+1)%3,(i+2)%3
                if m%2:j,k=k,j
                return minus(plus(a[i],b[j]),plus(b[i],b[k]))
            B=restrict(B,plus(form(r),form(s)) if e==1 else minus(form(r),form(s)))
        tree(B,stream)
        stats['signed matchings']+=1
    check(next(stream,None) is None,'trailing certificate')
    for key in sorted(stats):print(key,stats[key])

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('anchors.txt')
    with path.open(encoding='ascii') as data:verify(data)
