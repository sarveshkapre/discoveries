#!/usr/bin/env python3
"""Independent exact jet audit. Standard library only; no producer imports."""
import json
from fractions import Fraction
from math import gcd,lcm,factorial,prod
from pathlib import Path
from collections import defaultdict

import sys

def mul(A,B,r):
    return [sum(A[i]*B[d-i] for i in range(max(0,d+1-len(B)),min(len(A)-1,d)+1)) for d in range(r)]

def polyprod(X,Y,r):
    return mul(X,Y,r)

def evalP(X,k,r):
    V=[1]+[0]*(r-1)
    for i in range(1,k+1):
        A=X[:r]+[0]*max(0,r-len(X));A[0]+=i
        V=mul(V,A,r)
    return V

def inverse_at_grid(k,i,A,B,r):
    # A P(X)=B z mod z^r, X(0)=-i. Lift over integers.
    X=[-i]+[0]*(r-1)
    derivative=A*prod(j-i for j in range(1,k+1) if j!=i)
    for h in range(1,r):
        V=evalP(X,k,h+1)
        rhs=(B if h==1 else 0)-A*V[h]
        assert rhs%derivative==0,(k,i,A,B,h)
        X[h]=rhs//derivative
    assert [A*v for v in evalP(X,k,r)]==[0,B]+[0]*(r-2)
    return X

def ppows(X,k,r):
    V=[[1]+[0]*(r-1)]
    for v in range(1,k):V.append(mul(V[-1],X,r))
    return V

def ratios(k):
    # Count exact product/LCM defects over a full period of their valuation functions.
    P=lcm(*range(1,k+1)); ds=set()
    for n in range(P):
        nums=range(n+1,n+k+1)
        ds.add(prod(nums)//lcm(*nums))
    return {(a//gcd(a,b),b//gcd(a,b)) for a in ds for b in ds if a<b}

def check_certificate(data):
    assert len(data)==319
    groups=defaultdict(list)
    for row in data:groups[row['k'],row['a'],row['b']].append(row)
    expected={(k,a,b) for k in (5,6) for a,b in ratios(k)}
    assert set(groups)==expected
    jet_checks=0;out={}
    for (k,a,b),rows in sorted(groups.items()):
        assert {(z['i'],z['j']) for z in rows}=={(i,j) for i in range(1,k+1) for j in range(1,k+1)} and len(rows)==k*k
        r=k*(k-1)//2+1;K=factorial(k-1);D=(a*K)**2
        XX={i:ppows(inverse_at_grid(k,i,1,D,r),k,r) for i in range(1,k+1)}
        YY={j:ppows(inverse_at_grid(k,j,a,b*D,r),k,r) for j in range(1,k+1)}
        DD=[D**u for u in range(r)]
        # Coefficients at a grid cell are exact integers in the parameter z.
        # Directly evaluate supplied G, not the producer's Lagrange construction.
        basis={}
        for i in XX:
            for j in YY:
                basis[i,j]=[[mul(XX[i][v],YY[j][w],r) for w in range(k)] for v in range(k)]
        max_bound=0
        for row in rows:
            terms=row['terms'];assert row['r']==r
            assert all(type(i) is int for term in terms for i in term)
            assert terms and len({tuple(t[:3]) for t in terms})==len(terms)
            assert all(0<=u<r and 0<=v<k and 0<=w<k and c!=0 for u,v,w,c in terms)
            degree=max(k*u+v+w for u,v,w,c in terms)
            assert degree<k*r
            B=sum(abs(c)*factorial(k+1)**u for u,v,w,c in terms)
            lead=[sum(c for u,v,w,c in terms if w==j and k*u+v+w==degree) for j in range(k)]
            assert any(lead)
            A,T=int(row['root_lower']),int(row['root_den'])
            assert A>0 and T>0 and a*A**k<b*T**k<a*(A+1)**k
            lo=sum(c*Fraction((A+(c<0))**j,T**j) for j,c in enumerate(lead))
            hi=sum(c*Fraction((A+(c>0))**j,T**j) for j,c in enumerate(lead))
            assert lo>0 or hi<0
            lower=lo if lo>0 else -hi
            C=(a*K)**(r*(r-1)//2)
            bound=max(k, (B*(2*b)**(k-1)*(1+k*(k-1))//lower)+1, C*B*(2*b)**(k-1)*K**r)
            assert bound==int(row['bound'])
            assert bound<10**(204 if k==5 else 546)
            max_bound=max(max_bound,bound)
            scaled=[(u,v,w,c*DD[u]) for u,v,w,c in terms]
            for cell,V in basis.items():
                if cell==(row['i'],row['j']):continue
                accum=[0]*r
                for u,v,w,c in scaled:
                    series=V[v][w]
                    for h in range(r-u):accum[u+h]+=c*series[h]
                assert not any(accum),(k,a,b,row['i'],row['j'],cell)
                jet_checks+=1
        out[f'{k}:{b}/{a}']={'polynomials':len(rows),'max_bound_digits':len(str(max_bound))}
        print(k,a,b,'checked',len(rows),'max digits',len(str(max_bound)),flush=True)
    report={'status':'pass','polynomials':len(data),'exact_zero_jets':jet_checks,'groups':out}
    assert jet_checks==9240
    return report


if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    if len(sys.argv)!=2:raise SystemExit('Pass the scratch directory as the only argument.')
    root=Path(sys.argv[1])
    report=check_certificate(json.loads((root/'transport_certificate.json').read_text()))
    with (root/'transport_verifier_receipt.json').open('x') as stream:
        stream.write(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report),flush=True)
