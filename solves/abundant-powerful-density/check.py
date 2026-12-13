"""Recompute finite powerful-abundant counts in two ways and compare the exact enclosures."""
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from math import isqrt,prod
from pathlib import Path
import json

@cache
def factors(n):
    answer=[]
    d=2
    while d*d<=n:
        count=0
        while n%d==0:
            n//=d;count+=1
        if count:answer.append((d,count))
        d=3 if d==2 else d+2
    if n>1:answer.append((n,1))
    return tuple(answer)

def main():
    limit=10**9
    values=[]
    b=1
    while b**3<=limit:
        exps=factors(b)
        if all(e==1 for _,e in exps):
            for a in range(1,1+isqrt(limit//b**3)):
                m=a*a*b**3
                combined={p:2*e for p,e in factors(a)}
                for p,_ in exps:combined[p]=combined.get(p,0)+3
                sigma=prod((p**(e+1)-1)//(p-1) for p,e in combined.items())
                if sigma>2*m:values.append(m)
        b+=1
    values.sort()
    assert len(set(values))==len(values)
    counts=[bisect_right(values,10**k) for k in range(1,10)]
    assert counts==[0,3,23,82,297,1000,3268,10534,33799]
    # An independent sieve checks both divisor sums and powerful membership.
    cap=100000; sigma=[0]*(cap+1);powerful=bytearray([1])*(cap+1)
    for d in range(1,cap+1):
        for n in range(d,cap+1,d):sigma[n]+=d
    for p in range(2,cap+1):
        if sigma[p]!=p+1:continue
        for n in range(p,cap+1,p):
            if n%(p*p):powerful[n]=0
    assert [n for n in range(1,cap+1) if powerful[n] and sigma[n]>2*n]==values[:bisect_right(values,cap)]
    print('Abundant powerful counts through powers of ten:',counts)
    print('Unique square-cube enumeration agrees with the independent sieve through 100000.')
    info=json.loads(Path(__file__).with_name('comparison.json').read_text())
    lo,hi,den=info['local_numerators_and_denominator']
    a,b,q=info['public_pr_161300_numerators_and_denominator']
    assert F(507,1000)<=F(a,q)<F(lo,den)<F(hi,den)<F(b,q)<F(508,1000)
    print('Exact interval containment verified against the two numerators specified in PR 161300.')
if __name__=='__main__':main()
