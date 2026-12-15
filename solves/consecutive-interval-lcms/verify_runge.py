#!/usr/bin/env python3
"""Independent polynomial positivity and finite-branch verifier; stdlib only."""
import json
from math import comb,prod,lcm,gcd
from pathlib import Path
R=Path(__file__).resolve().parent

def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mul(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):z[i+j]+=x*y
    return z

def powp(a,k):
    z=[1]
    for _ in range(k):z=mul(z,a)
    return z

def diff(a,b):return add(a,[-v for v in b])
def trim(a):
    while len(a)>1 and a[-1]==0:a.pop()
    return a

def shift(a,N):return [sum(a[j]*comb(j,i)*N**(j-i) for j in range(i,len(a))) for i in range(len(a))]
def sign(a,N):
    a=trim(a);assert not any(a[1::2]);b=shift(a[::2],N*N);assert all(v>0 for v in b);return b[::-1]
def valuations(x):
    d={};p=2
    while p*p<=x:
        if x%p==0:
            t=0
            while x%p==0:t+=1;x//=p
            d[p]=t
        p+=1
    if x>1:d[x]=1
    return d

def signature(n,k):
    d={}
    for t in range(n+1,n+k+1):
        for p,e in valuations(t).items():d[p]=max(e,d.get(p,0))
    return d

def missing_degrees(k):
    # Reduced pairs b/a with ab | Lambda_k / k, and every prime
    # valuation divisible by a common prime factor of k.
    limit=lcm(*range(1,k+1))//k
    return {(k,a,b) for b in range(2,limit+1) for a in range(1,b)
            if limit%(a*b)==0 and gcd(a,b)==1 and gcd(k,*valuations(a*b).values())>1}


def verify(c):
    assert len(c['polynomial_signs'])==4 and len(c['results'])==5
    p9=[0,1]
    for r in (1,2,3,4):p9=mul(p9,[-r*r,0,1])
    p10=[1]
    for r in (1,3,5,7,9):p10=mul(p10,[-r*r,0,1])
    h9=[0,0,-10,0,1] # x H9
    h10=[0,0,7887,0,-660,0,8] # 8x H10
    e9=mul(p9,[0,0,0,1]);e10=[64*v for v in mul(p10,[0,0,1])]
    exprs=[(diff(e9,powp(add(h9,[-10]),3)),20), (diff(powp(add(h9,[-9]),3),e9),20), (diff(e10,powp(add(h10,[-40800]),2)),1000),(diff(powp(add(h10,[-40000]),2),e10),1000)]
    for z,(e,N) in zip(c['polynomial_signs'],exprs):
        assert z['k']==(9 if N==20 else 10)
        assert z['minimum_x']==N and z['positive_shifted_coefficients']==sign(e,N)
    assert all(v>0 for v in shift(add(h9,[-10]),20))
    assert all(v>0 for v in shift(add(h10,[-40800]),1000))
    expected={(9,1,8),(10,4,9),(10,1,4),(10,1,9),(10,1,36)}
    assert expected==missing_degrees(9)|missing_degrees(10)
    assert {(z['k'],z['a'],z['b']) for z in c['results']}==expected
    counts=0;hits=[]
    for k in (9,10):
        rows=[z for z in c['results'] if z['k']==k]
        limit=14 if k==9 else 122394
        M=2*limit+k+1
        # Independent exact product generation: rolling product via exact division.
        p=prod(range(1,k+1));pmap={p:0};pv=[p]
        for n in range(1,M+1):
            assert p%n==0;p=p//n*(n+k);pmap[p]=n;pv.append(p)
        for z in rows:
            a,b=z['a'],z['b'];assert z['max_n']==limit and z['max_m']==M
            got=[]
            for n in range(limit+1):
                counts+=1
                q,r=divmod(b*pv[n],a)
                if r or q not in pmap:continue
                m=pmap[q];assert m>n
                eq=signature(n,k)==signature(m,k)
                got.append([n,m,eq]);assert not(eq and m>=n+k)
            assert got==z['product_hits'] and z['disjoint_lcm_hits']==[]
            hits+=got
    out={'status':'pass','integer_product_targets_checked':counts,'exact_product_hits':hits,'disjoint_collisions':0}
    assert counts==489595
    return out


if __name__=='__main__':
    import sys
    if not __debug__:raise SystemExit('Enable assertions.')
    if len(sys.argv)!=2:raise SystemExit('Pass the scratch directory as the only argument.')
    out=verify(json.loads((R/'runge_certificate.json').read_text()))
    with (Path(sys.argv[1])/'runge_verifier_receipt.json').open('x') as stream:
        stream.write(json.dumps(out,indent=2)+'\n')
    print(out)
