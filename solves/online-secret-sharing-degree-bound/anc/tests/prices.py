"""Rational arithmetic for the bounds in the article and guide.

Exercising examples and boundary cases is separate from proving the bounds.
These tests check no assumptions on an entropy model.
"""
from fractions import Fraction as F
from math import ceil,comb
from finite import require


def check(n):
    graph, triple, all_groups = [2-F(1,2*n-j) for j in [6,5,4]]
    arbitrary = 2-F(4,8*n-23)
    require(graph < arbitrary < triple < all_groups, "class comparisons")
    require(ceil(1/(2-arbitrary))==2*n-5, "one-symbol threshold")
    require((graph,triple,all_groups)==tuple(F(2*k-1,k) for k in range(2*n-6,2*n-3)), "packet sizes")
    low=F(1,2*n-4)
    high=F(1,2*n-6)
    require(high-low == F(2,(2*n-4)*(2*n-6)), "knowledge benefit")
    require(low < F(4,8*n-23) < high, "additive bounds")
    require(F(1,4*n-4) < F(2,8*n-23) < high/2, "fractional bounds")
    require(F(3,4*n-4) >= low, "caps above two")
    require((F(3,4*n-4) >= high) == (n>=7), "boundary for the reduction")
    if n==5:
        require((graph,arbitrary,triple,all_groups)==(F(7,4),F(30,17),F(9,5),F(11,6)), "five")
    if n==100:
        require((low,high)==(F(1,196),F(1,194)) and high-low<F(53,10**6), "hundred")


def grid(r,d,h):
    size = h**(d-1)
    n = r*size
    pool = (r-1)*size-(r-2)*d
    m = pool-2*d+2
    c = comb(d,2)
    require(m==(r-1)*size+2-r*d and m>=0, "pool size")
    stop = F(m*d+c,m+c)
    require(stop==d-F((d-1)*c,m+c), "star inequality")
    require(stop<=d-F(d,4*n-4), "bracketing")
    if (r,d,h)==(3,3,5):
        require((n,pool,m,stop)==(75,47,43,F(66,23)), "worked example")


if __name__=="__main__":
    for n in range(5,5001):
        check(n)
    for r in range(2,13):
        for d in range(2,13):
            for h in range(2*r-1,2*r+6):
                grid(r,d,h)
    print("Rational comparisons at 4996 population sizes and 847 grid parameter triples.")
    print("The additive comparison with the path is tight at n=7 and fails at n=6.")
