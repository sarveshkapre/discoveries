"""Independent literal word counts, reciprocal determinants and a shifted-block control."""
from functools import cache
from itertools import product
from math import comb

@cache
def words(remaining, last=-1):
    if not any(remaining):return 1
    total=0
    for i,count in enumerate(remaining):
        if count and (last<0 or abs(i-last)<=1):
            smaller=remaining[:i]+(count-1,)+remaining[i+1:]
            total+=words(smaller,i)
    return total

@cache
def denominator_terms(d):
    # The determinant of a consecutive run of the path adjacency follows
    # D_j = D_{j-1} - D_{j-2}, with D_0 = D_1 = 1.
    minors=[1,1]
    for k in range(2,d+1):minors.append(minors[-1]-minors[-2])
    terms=[]
    for mask in product((0,1),repeat=d):
        if not sum(mask):continue
        coeff=(-1)**sum(mask)
        run=0
        for bit in (*mask,0):
            if bit:run+=1
            elif run:
                coeff*=minors[run]
                run=0
        if coeff:terms.append((mask,coeff))
    return terms

@cache
def inverse_determinant(index):
    if not any(index):return 1
    total=0
    for bits,coefficient in denominator_terms(len(index)):
        if all(n>=b for n,b in zip(index,bits)):
            total-=coefficient*inverse_determinant(tuple(n-b for n,b in zip(index,bits)))
    return total

def scale(index,q):
    return tuple(q*n for n in index)

def three_adjacent(n,b):
    # Sum the two outer cut indices by Vandermonde before summing the two
    # internal cuts. Endpoints have multiplicity b, the three inner ones n.
    sides=[comb(n,i)*comb(n-i+b,b) for i in range(n+1)]
    return sum(sides[u]*comb(n,u)*comb(n-u,v)*sides[v]
               for u in range(n+1) for v in range(n+1-u))

def main():
    cases=0
    for d in range(1,5):
        for vector in product(range(3),repeat=d):
            for p in (5,7):
                assert (words(scale(vector,p))-words(vector))%p**3==0
                cases+=1
    print(cases,'literal first-scale congruences including unequal and zero coordinates.')
    count=0
    for d in range(1,4):
        for vector in product(range(2),repeat=d):
            for p,r in ((5,1),(7,1),(5,2)):
                q=p**r
                assert (inverse_determinant(scale(vector,q))-inverse_determinant(scale(vector,q//p)))%q**3==0
                count+=1
    print(count,'unshifted cubic checks via formal-series inversion of the path determinant.')
    raw=(three_adjacent(24,5),three_adjacent(4,1))
    assert tuple(n%625 for n in raw)==(277,27)
    assert inverse_determinant((1,4,4,4,1))==raw[1]
    print('Three adjacent shifts with exterior multiplicities 5 and 1 give residues 277 and 27 modulo 625. The difference has 5-adic valuation three.')
if __name__=='__main__':main()
