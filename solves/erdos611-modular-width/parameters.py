"""Exact small anchors and constructive checks. No floating point."""
from fractions import Fraction as F
from itertools import combinations,product

def check(b):
    if not b:
        raise ArithmeticError('comparison failed')

def parameters():
    for n,(u,v,pct) in enumerate([(1,1,50),(10,17,52),(5,12,51),(13,40,53),
                                    (4,15,55),(9,40,58),(1,5,59),(7,40,62)],2):
        a=F(1,max(2,2*n-3))
        c=F(pct,100)
        q=F(u,v)
        b=(1-a)*c/(n-1)
        r=b*(1+q)/q
        check(n*a<=1 and (2*n-3)*a<=1 and 0<q<=1)
        check(F(n,n-1)**v<=2**u)
        check(c**v<=a**u)
        check((1/(1+q))**v<=r**u)
        print(n,'cut',a,'upper power',q,'anchor',c)
    check(F(3,5)**6<=F(1,20) and F(19,20)*F(3,5)>F(5,9))
    check(F(3,2)**5<=2**3 and 3**3<=2**5)
    print('Tail and chord comparisons passed.')

def prefixes(indices,depth,word=()):
    # A full binary tree with one leaf per index.
    if len(indices)==1:
        return {indices[0]:word}
    check(depth>len(word))
    n=len(indices)//2
    return prefixes(indices[:n],depth,word+(0,)) | prefixes(indices[n:],depth,word+(1,))

def codes(q):
    bits=(q-1).bit_length()
    witnessed=set()
    for b in range(bits):
        sides=[[i for i in range(q) if (i>>b)&1==v] for v in (0,1)]
        check(all(sides))
        pools=[]
        for side in sides:
            label=prefixes(side,bits)
            seen=set()
            for word in product(range(2),repeat=bits):
                choices=[v for v in side if word[:len(label[v])]==label[v]]
                check(len(choices)==1)
                seen.update(choices)
            check(seen==set(side))
            pools.append(seen)
        witnessed.update(tuple(sorted(e)) for e in product(*pools))
    check(witnessed==set(combinations(range(q),2)))

def split(q):
    # Complete list of quotient supports, followed by the weighted hitting recurrence.
    centers=set(range(q))
    edges=[centers]+[(centers-{i})|{i+q} for i in range(q)]
    candidates=[set(c) for k in (1,2) for c in combinations(range(2*q),k)]
    pairs=[p for p in candidates if all(p&e for e in edges)]
    check(all(len(p)==2 for p in pairs))
    check(set(map(frozenset,pairs))=={frozenset((i,q+i)) for i in centers}|
          set(map(frozenset,combinations(centers,2))))
    for v in range(1,2*q+1):
        for p in combinations(range(2*q),v):
            if all(set(p)&e for e in edges):
                check(any(b.issubset(p) for b in pairs))
    N,I,T=1,1,1
    for d in range(1,21):
        a=[I]*q+[1]*q
        b=[T]*(2*q)
        Ih=min(sum(a[i] for i in c) for c in edges)
        Th=min(sum(b[i] for i in c) for c in pairs)
        check(Ih==(q-1)*I+1 and Th==2*T)
        N,I,T=q*(N+T),Ih,Th
        check(N==q**d+q*((q**d-2**d)//(q-2)))
        check(I==(q-1)**d+((q-1)**d-1)//(q-2))
    print('Split',q,'leaf-pair and center-pair transversals',len(pairs))

if __name__=='__main__':
    parameters()
    for q in range(3,9):
        split(q)
    for q in range(3,65):
        codes(q)
    print('Binary selectors checked at every size from 3 through 64.')
