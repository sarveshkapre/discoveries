"""Moments within thirteen classes of child splits.

The random vector X has entries P_j^s. Each box contains the probability
of a class and its UNCONDITIONAL contributions E[X_j 1_class].
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import accumulate

from ranks import moments

S = Q(93, 200)
N = 16
D = 64
UNIT = 10**17
TAIL = Q(12*(D+2)**2, 2**(D+1))


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert type(self.lo) in (Q, int) and type(self.hi) in (Q, int)
        assert self.lo <= self.hi

    def __add__(self, other):
        x = box(other)
        return Box(self.lo+x.lo, self.hi+x.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        x = box(other)
        bounds = [u*v for u in (self.lo, self.hi) for v in (x.lo, x.hi)]
        return Box(min(bounds), max(bounds))

    __rmul__ = __mul__

    def coarse(self):
        return Box(Q((self.lo*UNIT)//1, UNIT), Q(-((-self.hi*UNIT)//1), UNIT))


def box(x):
    return x if isinstance(x, Box) else Box(x, x)


def power(x):
    """An enclosing interval for x^(93/200) by integer comparisons."""
    assert 0 <= x <= 1
    if x in (0, 1):
        return box(x)
    a, b = 0, UNIT
    left = x.numerator**93 * UNIT**200
    mul = x.denominator**93
    while b-a > 1:
        mid = (a+b)//2
        if mid**200 * mul <= left:
            a = mid
        else:
            b = mid
    assert a**200 * mul <= left <= b**200 * mul
    return Box(Q(a, UNIT), Q(b, UNIT))


def product(a, b):
    """Multiply series through degree D."""
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(D+1)]


def series():
    # K times 2^(1+s), (1-t)^s and 1+log(1-t).
    w, p = [Q(1)], [Q(1)]
    for n in range(1, D+1):
        w.append(w[-1]*(S+n)/(2*n))
        p.append(p[-1]*(n-1-S)/n)
    k = list(accumulate(w))
    ell = [Q(1)] + [-Q(1, n) for n in range(1, D+1)]
    c = [1/(S+n+1) for n in range(D+1)]
    k0 = [2-Q(1, 2**n) for n in range(D+1)]
    return product(k0, ell), product(product(k, p), ell), k, product(k, p), product(k, c)


def primitive(coeff, x, offset=Q(0)):
    """Enclose the integral from 0 to x of t^offset times a series."""
    assert 0 <= x <= Q(1, 2)
    if not x:
        return box(0)
    # The absolute coefficient bound 4(j+1)^2 gives a geometric majorant.
    val = sum(c*x**(j+1)/(j+1+offset) for j, c in enumerate(coeff))
    return Box(val-TAIL, val+TAIL).coarse()


def upper(x, a):
    """Largest atom at least x, for x >= 1/2."""
    assert Q(1, 2) <= x <= 1
    t = 1-x
    prob = primitive([Q(1)]*(D+1), t)
    lead = (1-power(x))*(1/S)
    # C(t) = integral of u^s/(1-u) from zero to t.
    rest = power(t)*primitive([Q(1)]*(D+1), t, S)
    return [prob, lead, *[rest*v for v in a[:-1]]]


def below_half(x, a, polys):
    """Largest atom between x and 1/2. The remaining maximum is constrained."""
    assert Q(1, 3) <= x <= Q(1, 2)
    t = 1-x/(1-x)
    prob, head, k, kp, kc = polys
    scale = power(Q(1, 2))*Q(1, 2)
    mass = primitive(prob, t)*Q(1, 2)
    first = scale*primitive(head, t)
    base = scale*primitive(k, t)
    second = base*a[0] - (base-scale*primitive(kp, t))*(1/S)
    mix = scale*t*power(t)*primitive(kc, t, S+1)
    return [mass, first, second, *[base*a[j-1]-mix*a[j-2] for j in range(2, N)]]


def difference(a, b):
    assert len(a) == len(b)
    return [(x-y).coarse() for x, y in zip(a, b)]


def shapes():
    a = [Box(*b).coarse() for b in moments(S, N, 18, 48)]
    polys = series()
    half = upper(Q(1, 2), a)
    low = below_half(Q(1, 3), a, polys)
    mid = below_half(Q(41, 100), a, polys)
    out = [difference(difference([box(1), *a], half), low), difference(low, mid), mid]
    # For a largest atom above half, the renormalized remainder is fresh.
    # Split these classes again by whether its largest atom exceeds 0.62.
    mark = upper(Q(62, 100), a)
    edges = [Q(i, 100) for i in [50, 62, 76, 87, 95, 100]]
    for x, y in zip(edges, edges[1:]):
        all_in_band = difference(upper(x, a), upper(y, a))
        scale = (upper(x, [box(1)]*N)[2] - upper(y, [box(1)]*N)[2])
        marked = [all_in_band[0]*mark[0], all_in_band[1]*mark[0],
                  *[scale*v for v in mark[1:-1]]]
        out += [marked, difference(all_in_band, marked)]
    assert len(out) == 13 and all(len(row) == N+1 for row in out)
    for row in out:
        assert all(0 < b.lo <= b.hi <= 1 for b in row)
    for j, expected in enumerate([box(1), *a]):
        total = sum(row[j] for row in out)
        assert total.lo <= expected.hi and total.hi >= expected.lo
    return [[v.coarse() for v in row] for row in out]
