"""Independent exact check of the size-biased branch law.
Grow labelled planted trees by their vertex rates. No plane slots, branch
transition recursion, or sampling is used here. Python standard library.
"""
from fractions import Fraction as Q
from math import comb, prod
from collections import defaultdict
from decimal import Decimal, getcontext

def rising(x,k):
    return prod(x+i for i in range(k))

def check(a,n):
    sigma = Q(1) if a is None else (1+a)/(2+a)
    mass = defaultdict(Q)
    paths = 0
    def extend(deg,branch,weight):
        nonlocal paths
        if len(deg)==n:
            paths += 1
            for z in branch[1:]:
                mass[branch.count(z)] += weight/(n-1)
            return
        w = [Q(1) if a is None else v+a for v in deg]
        total = sum(w)
        for i,rate in enumerate(w):
            nxt = deg.copy()
            nxt[i] += 1
            extend(nxt+[1], branch+[len(deg) if i==0 else branch[i]], weight*rate/total)
    extend([1],[0],Q(1))
    beta = {r+1:comb(n-2,r)*rising(sigma,r)*rising(Q(1),n-2-r)/rising(1+sigma,n-2)
            for r in range(n-1)}
    assert sum(mass.values())==1 and mass==beta
    squares = (n-1)*sum(s*p for s,p in mass.items())
    assert 2*squares <= n*n
    if a==0:
        assert squares == Q(n*n-1,3)
    return paths

if __name__=='__main__':
    assert __debug__
    for a in [None, Q(-3,4),Q(0),Q(2)]:
        print('uniform' if a is None else f'a={a}',sum(check(a,n) for n in range(2,9)),'histories')
    getcontext().prec=225
    L = Decimal(40**4)
    K = 16*(4*L**3)**4
    eps = -(1-1/(16*K*K)).ln()/(2*L.ln())
    assert Decimal('2.01e-164')<eps<Decimal('2.02e-164')
    print('epsilon',format(eps,'.8e'))
