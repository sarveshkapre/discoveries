"""A rectangular lower density for adjacent gamma jumps in logarithmic coordinates."""
from fractions import Fraction as Q
from math import factorial

from shapes import Box, S

B = 10**23
M = 512
START, END = -12, 3
GROUPS = 16
SPAN = M//8
GAMMA_UPPER = Q(89, 100)


def ceil_div(a, b):
    return -((-a)//b)


def expo(a, b):
    """Return integer lower and upper bounds on B*exp(a/b)."""
    assert b > 0 and abs(a) <= 32*b
    t = low = B
    for j in range(1, 23):
        t = t*abs(a)//(32*b*j)
        low += t
    # Each term lost less than 2 units by rounding. The argument is at most 1.
    high = low+44+ceil_div(2*B, factorial(23))
    for _ in range(5):
        low = low*low//B
        high = ceil_div(high*high, B)
    if a < 0:
        return B*B//high, ceil_div(B*B, low)
    return low, high


def mesh():
    """Bracket h(t)=exp(-exp t) and A(t)=exp(s t) on grid points."""
    h, a = [], []
    u, v = S.numerator, S.denominator
    for k in range(START*M, END*M+1):
        lo, hi = expo(k, M)
        h.append((expo(-hi, B)[0], expo(-lo, B)[1]))
        a.append(expo(u*k, v*M))
    return h, a


def tail(h):
    """Enclose E(t)=integral from t to infinity of h, in units of 1/(BM)."""
    # At END=3, E(t) <= h(t)/exp(t) < 10^-8.
    assert expo(END, 1)[0] > 20*B and h[-1][1] < B//10**7
    out = [(0, B*M//10**8)]
    for k in reversed(range(len(h)-1)):
        lo, hi = out[-1]
        out.append((lo+h[k+1][0], hi+h[k][1]))
    return out[::-1]


def check_gamma(h):
    """Integral of exp((1+s)t)*h(t) on the line."""
    u, v = (1+S).numerator, (1+S).denominator
    body = sum(h[j][1]*expo(u*(START*M+j+1), v*M)[1] for j in range(len(h)-1))
    small = Q(expo(u*START, v)[1], B)/(1+S)
    # For x >= exp(3) > 20, x^s exp(-x) <= x exp(-x).
    large = 21*Q(expo(-20, 1)[1], B)
    assert small + Q(body, B*B*M) + large < GAMMA_UPPER


def tables(ranks=(1, 3, 5)):
    """Submeasure weights of the first and second member of each adjacent pair.

    The common factor (exp(s/M)-1)/(s/M) from cell integration is
    at least one and is dropped before taking the positive part.
    """
    h, powers = mesh()
    check_gamma(h)
    e = tail(h)
    n = len(h)-1
    # The second point has density factor h(y) exp(-E(y)).
    # Prefix sums of its lower step weights with and without exp(s t_j).
    right, low, high = [0], [0], [0]
    for j in range(n):
        g = h[j+1][0]*expo(-e[j][1], B*M)[0]//B
        right.append(right[-1]+g)
        low.append(low[-1]+g*powers[j][0])
        high.append(high[-1]+g*powers[j][1])
    for rank in ranks:
        assert rank in (1, 3, 5)
        data = [[0]*4 for _ in range(GROUPS)]
        denom = (B*M)**(rank-1)*factorial(rank-1)
        for k in range(n):
            # First point density factor h(x) E(x)^(rank-1)/(rank-1)!.
            f = h[k+1][0]*e[k+1][0]**(rank-1)//denom
            b = k
            for r, row in enumerate(data):
                if b == 0:
                    break
                c = max(0, b-SPAN) if r+1 < GROUPS else 0
                row[0] += f*(right[b]-right[c])*powers[k][0]
                row[1] += f*(right[b]-right[c])*powers[k][1]
                row[2] += f*(low[b]-low[c])
                row[3] += f*(high[b]-high[c])
                b = c
            assert b == 0
        norm = Q(1, M*M*B**3)/GAMMA_UPPER
        yield rank, [(Box(a*norm, b*norm).coarse(), Box(c*norm, d*norm).coarse())
                     for a, b, c, d in data]
