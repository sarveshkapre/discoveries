"""An upper bound for the two-tree exponent by a 50th moment.

Only exact integer and rational operations are used. All the hatted
quantities in the proof are upper bounds. No random choices or external
packages are needed.
"""
from fractions import Fraction as Q
from math import comb, isqrt

P = 50
N = P-1
UNIT = 10**12


def ceildiv(a, b):
    return -(-a//b)


def up(x):
    return ceildiv(x.numerator*UNIT, x.denominator)


def sqrt_up(q):
    """An integer upper bound on UNIT times the square root."""
    assert q >= 0
    return isqrt(q.numerator*UNIT**2//q.denominator)+1


def density_factor(x):
    """Enclose x times the density of the largest piece on [1/3,1]."""
    assert Q(1, 3) <= x <= 1
    if x >= Q(1, 2):
        return Q(1), Q(1)
    z = 1-x/(1-x)
    assert 0 <= z <= Q(1, 2)
    top = 1-sum(z**k/k for k in range(1, 21))
    return top-Q(1, 21*2**20), top


def classes(h):
    """Endpoints and a lower probability in units of 1/UNIT."""
    grid = [Q(i, 6*h) for i in range(2*h, 6*h+1)]
    values = [density_factor(x) for x in grid]
    upper = Q(0)
    out = []
    for i, (x, y) in enumerate(zip(grid, grid[1:])):
        out.append((x, y, int(UNIT*(y-x)*values[i][0]/y)))
        upper += (y-x)*values[i+1][1]/x
    out.append((Q(0), grid[0], int(UNIT*(1-upper))))
    assert all(k > 0 for _, _, k in out)
    assert sum(k for _, _, k in out) <= UNIT
    return out


def affinity(h):
    """Upper moments of the best affinity of two independent ranked rows."""
    cells = classes(h)
    loss = [0]*P
    for a, _, mass in cells:
        for _, b, other in cells:
            if b >= a:
                continue
            # Cauchy-Schwarz on all but the largest pair.
            c = min(UNIT, sqrt_up(a*b)+sqrt_up((1-a)*(1-b)))
            w = 2*mass*other
            power = UNIT
            for k in range(1, P):
                power = ceildiv(power*c, UNIT)
                loss[k] += w*(UNIT-power)
    ans = [UNIT-x//UNIT**2 for x in loss]
    assert ans[0] == UNIT and min(ans) > 0
    return ans


def factor(r):
    """Upper bound on L(r), in units of 1/UNIT.

    L=(1-r^2)^(95/4) / [(1+r)^(1/2) ((2+3 sqrt(1-r^2))/5)^49].
    """
    u = 1-r*r
    root_lo = sqrt_up(u)-1
    q = u**95/(1+r)**2 * Q(5*UNIT, 2*UNIT+3*root_lo)**(4*N)
    y = isqrt(isqrt(q.numerator*UNIT**4//q.denominator))+1
    assert (y-1)**4*q.denominator <= q.numerator*UNIT**4 <= y**4*q.denominator
    return y


def upper_score(h=80, bins=384, steps=160):
    """Return an exact rational upper bound on the contraction factor."""
    f = affinity(h)
    weights = [comb(N, k)*v for k, v in enumerate(f)]
    result = 0
    for i in range(bins):
        r = Q(i, bins)
        t = (1-r)/(1+r)
        rt = sqrt_up(t)
        # b(x) = sqrt((1-x)(1-x*t)), x = z^2.
        b = [sqrt_up((1-x)*(1-x*t)) for x in
             (Q(j*j, steps**2) for j in range(steps+1))]
        row = 0
        for j in range(steps):
            # a is an upper bound for H=x sqrt(t)+b, c is a lower bound for b.
            a = min(UNIT, ceildiv(j*j*rt, steps**2)+b[j])
            c = b[j+1]-1
            assert 0 <= c <= a
            # Enclose the expected power of (2+3(a-c)+3c F)/5.
            left, right = 2*UNIT+3*(a-c), 3*c
            term = weights[0]
            v = 1
            for w in weights[1:]:
                v *= right
                term = term*left + w*v
            row += term
        result += factor(r)*row
    return Q(8*result, (5*UNIT)**N * UNIT**2 * bins * steps)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    k = upper_score()
    assert 0 < k < 1
    print(f'Upper contraction at exponent 0.99 is at most {up(k)}/{UNIT} < 1.')
