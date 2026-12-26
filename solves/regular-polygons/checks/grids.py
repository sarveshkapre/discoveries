"""Exact finite checks for the regular-polygon rigidity theorem.
The complex reduction is by polynomial division in Z[X]. Numbers in
the Lean files are separately checked here against the small remainders.
"""
from pentagons import powers,phi,rotations
from itertools import product
from math import gcd,lcm

HEPTAGONS=((6,6,14,21,24,21,14),(6,12,21,28,28,21,12),(12,14,18,21,21,18,14))

def grid(k,m):
    assert m%k==m%2==0
    t=m//k
    p=powers(m)
    K=range(1,m//2)
    def h(i):return tuple(a+b for a,b in zip(p[i%m],p[-i%m]))
    H={i:h(i) for i in K}
    J={i:tuple(sum(r) for r in zip(h(i),h(i+t),h(i-t))) for i in K}
    D={v:key for key,v in H.items()}
    assert len(D)==len(H)
    B=16 if k==5 else 32
    M=sum(B**j*c for j,c in enumerate(phi(m)))
    dim=len(phi(m))-1
    assert max(abs(c) for u in H.values() for c in u)<=2
    assert M>2*k*(B**dim-1)//(B-1)
    assert len({(B**i+B**(m-i))%M for i in K})==len(H)
    print('sides',k,'grid',m,'degree',dim,'base',B,'modulus',M)
    def meet(a,b):return abs(a-b)<=t and t<=a+b<=m-t
    all_rows=set()
    for a,b,c in product(K,repeat=3):
        if not (a<=b and a<=c and 4*a<=m and meet(a,b) and meet(b,c)):continue
        r=[a,b,c]
        while len(r)<k:
            d=D.get(tuple(x+y-z for x,y,z in zip(H[r[-3]],J[r[-1]],J[r[-2]])),0)
            if d<a or not meet(r[-1],d) or d>m//2-a:break
            r.append(d)
        if len(r)!=k or min(r)!=a or b>r[-1] or max(r)>m//2-a or not meet(a,r[-1]):continue
        if not any(map(sum,zip(*(H[i] for i in r)))):continue
        if len(set(r))==1:continue
        # Check *every* forbidden Fourier mode independently, including its conjugate.
        for mode in range(2,k-1):
            assert not any(map(sum,zip(*(p[(mode*t*j+s*i)%m]
                for j,i in enumerate(r) for s in (1,-1)))))
        all_rows.add(tuple(r))
    print('nonconstant, nonzero rows',len(all_rows),sorted(all_rows))
    if k==5:assert len(all_rows)==13
    if k==7:
        assert all_rows==set(HEPTAGONS)
        full=set()
        for v in HEPTAGONS:
            assert any(v[i:]+v[:i]==v[::-1] for i in range(7))
            orbit={v[i:]+v[:i] for i in range(7)}
            orbit|={tuple(m//2-j for j in w) for w in orbit}
            assert not full&orbit and len(orbit)==14
            full|=orbit
            assert gcd(6,*v)==1 and len({i%2 for i in v})==2
            for j,i in enumerate(v):
                a,b=(12*j-i)%84,(12*j+i)%84
                assert a!=b and (a+b-24*j)%84==0
                c,d=(12*(j+1)-v[(j+1)%7])%84,(12*(j+1)+v[(j+1)%7])%84
                left,right=sorted((a,b))
                assert a in (c,d) or b in (c,d) or ((left<c<right)!=(left<d<right))
    elif k!=5: assert not all_rows

if __name__=='__main__':
    for k in range(5,11):grid(k,2*lcm(k,30 if k<=6 else 6))
    print('OK. Every grid, every Fourier mode and all three heptagon prototypes.')
