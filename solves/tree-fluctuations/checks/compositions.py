"""Exact tests for the probabilistic estimates with a fixed seed.

The dynamic program follows the successive colours drawn by the urn.
Conditional on a colour count, the new vertex picks any existing member
of that colour. Each update retains the multiplicities of parent histories.
The alternative count marks separators uniformly among the n−1 gaps.
"""
from collections import Counter
from itertools import combinations
from math import comb, factorial


def all_parts(n,k):
    for bars in combinations(range(1,n),k-1):
        cuts=(0,*bars,n)
        yield tuple(y-x for x,y in zip(cuts,cuts[1:]))


def update(row):
    new = Counter()
    for parts,multiplicity in row.items():
        for i,size in enumerate(parts):
            new[parts[:i]+(size+1,)+parts[i+1:]]+=multiplicity*size
    return new


def small_parts():
    cases=0
    for k in range(2,15):
        row=Counter({(1,)*k:1})
        for n in range(k,16):
            parts=list(all_parts(n,k))
            assert len(parts)==len(row)==comb(n-1,k-1)
            # The initial k-vertex seed shape is fixed.
            assert sum(row.values())==factorial(n-1)//factorial(k-1)
            assert set(row)==set(parts)
            assert len(set(row.values()))==1
            for s in range(1,k):
                # Since the law is exchangeable we can take the first s.
                pattern = Counter(p[:s] for p in parts)
                largest=comb(n-s-1,k-s-1)
                assert max(pattern.values())==largest
                assert largest*n**s <= len(parts)*k**s
                cases+=len(pattern)
            row=update(row)
    return cases


def balanced():
    checked=0
    for k in range(2,125):
        for n in range(k*k,11*k*k, max(1,k*k//23)):
            a=n//k
            b=a+n//(4*k*k)
            assert (n-(k-1)*a)*k<=2*n
            assert (n-(k-1)*b)*4*k>=3*n
            assert 1<=a<=b and b*k<=2*n
            assert (4*k*k*(b-a+1))**(k-1)>=comb(n-1,k-1)
            checked+=1
    return checked


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(f"{small_parts():,} prescribed prefixes of uniform compositions.")
    print(f"{balanced():,} tests of the simultaneous family-size restriction.")
    # A tempting but false shortcut is that two failures are independent.
    rows=list(all_parts(5,3))
    few=sum(p[0]==1 for p in rows)
    together=sum(p[0]==p[1]==1 for p in rows)
    assert (few,together,len(rows))==(3,1,6)
    assert together*len(rows)!=few**2
    print("For n=5,k=3 one specified singleton has probability 1/2, two have 1/6.")
