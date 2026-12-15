"""Rational bounds for the A_(N-1) mass cutoff. No numerical libraries."""
from fractions import Fraction as Q
from math import factorial, comb, isqrt, perm
from collections import Counter


class Interval:
    def __init__(self, lo, hi=None):
        self.lo, self.hi = Q(lo), Q(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __iter__(self):
        return iter((self.lo, self.hi))

    def __mul__(self, other):
        vals = [x*y for x in self for y in interval(other)]
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def __add__(self, other):
        other = interval(other)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __truediv__(self, other):
        x, y = interval(other)
        assert x > 0
        return self * Interval(1/y, 1/x)


def interval(x):
    return x if isinstance(x, Interval) else Interval(x)


def show(name, bounds, places=12):
    left, right = bounds
    scale = 10**places
    a, b = left*scale//1, -((-right*scale)//1)
    assert b-a <= 2 and Q(a,scale) <= left <= right <= Q(b,scale)
    def fmt(v):
        return ('-' if v<0 else '')+str(abs(v)//scale)+'.'+str(abs(v)%scale).zfill(places)
    print(f'{name} in [{fmt(a)}, {fmt(b)}]')


def derivative(x, k):
    # F^(k)(x) from terms j=0,...,19. For j>=20 and k<=4, the
    # ratio between adjacent nonzero terms is at most 2/(j+1)^2 < 1/2.
    assert 0 <= k <= 4 and 0 < x <= 1
    def term(j):
        return Q(perm(2*j,k), factorial(j)**2) * x**(2*j-k)
    lo = sum(term(j) for j in range((k+1)//2,20))
    return Interval(lo, lo+2*term(20))


def bracket(mass, lo, hi, depth):
    assert mass(lo).hi < Q(3,2) < mass(hi).lo
    for _ in range(depth):
        mid = (lo+hi)/2
        a,b = mass(mid)
        if b < Q(3,2):
            lo = mid
        elif a > Q(3,2):
            hi = mid
        else:
            raise AssertionError('increase precision before bisection')
    return Interval(lo, hi)


z = bracket(lambda x: derivative(x,0), Q(3,5), Q(7,10), 65)
D,E,R,S = [Interval(derivative(z.lo,k).lo,derivative(z.hi,k).hi) for k in range(1,5)]
G, Gp = z*z*E/2, z*E + z*z*R/2
J = z*z*z*R/3 + z*z*z*z*S/8
c = G/D
d = (c*Gp - c*c*E/2 - J)/D
show('z*',z)
show('c',c)
show('d',d)
show('c/z*',c/z)
show('d/z* - (c/z*)^2/2',d/z - c*c/(2*z*z))

# Coefficients of x^h q^e for zero-sum integer words with h nonzeros,
# before placing them at h of N positions. A single table works for all N.
M = 44
words = [{(0,0):1}]
for length in range(1,M+1):
    counts=Counter()
    for (total,e),value in words[-1].items():
        r=isqrt(M-e)
        for i in range(1,r+1):
            counts[total+i,e+i*i]+=value
            counts[total-i,e+i*i]+=value
    words.append(counts)
for N in (10,100,1000,10000,100000):
    coeff=[sum(comb(N,h)*words[h].get((0,e),0) for h in range(min(e,N)+1)) for e in range(M+1)]
    assert coeff[:5]==[1,0,N*(N-1),0,6*comb(N,4)] and not any(coeff[1::2])
    def theta(x):
        assert x<=Q(4,5) and N>=10
        v=Q(0)
        for a in reversed(coeff):
            v=v*(x/N)+a
        # Tail at x is <= 4^(-M-2) times the whole series at 4x.
        # The latter is bounded by exp(8x/(1-(4x/N)^3)) < exp(7) < 3^7.
        assert 8*x/(1-(4*x/N)**3)<7
        return Interval(v,v+Q(3**7,4**(M+2)))
    cut=bracket(theta,Q(3,5),Q(4,5),61)
    show('N='+str(N)+' z_N',cut)
    # Finite accuracy check, independent of the asymptotic proof.
    scaled=(cut - z - c/N - d/(N*N))*(N**3)
    assert -1 < scaled.lo <= scaled.hi < 1
