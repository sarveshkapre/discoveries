"""Exact counts classified by the omissions at all but two rows.
Use the loopless omission graph p. The distinguished vertex x receives
all but at most two of the possible n-1 omissions in this test.
"""
from collections import Counter
from math import factorial
from pathlib import Path


def constants(m):
    if m < 4:
        raise ValueError("need m >= 4")
    d = m - 1
    L = sum(factorial(d) // factorial(i) * m**i for i in range(m-1))
    R = m**(m-3)
    s, rem = divmod(L, d)
    H, rem1 = divmod(s-2*R, d-1)
    G, rem2 = divmod(s-2*H, d-2)
    X = H-2*R
    assert rem == rem1 == rem2 == 0 and X > 0 and G < H
    gap = (m-3)*R + (m-4)*X
    return d*L, gap, s, R, H, G


def prediction(p):
    n = len(p)
    m, d = n-1, n-2
    M, gap, s, R, H, G = constants(m)
    T = m*R
    x = Counter(p).most_common(1)[0][0]
    r = p[x]
    extra = [i for i, j in enumerate(p) if i != x and j != x]
    if len(extra) == 0:
        return M, "star"
    if len(extra) == 1:
        y, = extra
        return (M, "triangle") if r == y else (M-(s-T), "other")
    if len(extra) != 2:
        return None, "outside"
    y, t = extra
    a, b = p[y], p[t]

    def J(v, w):
        assert v != y and w != t
        if v == t and w == y:
            return 2*R
        if v == t or w == y or v == w:
            return H
        return G

    loss = 2*s - d*J(a,b)
    e = int(r != y) + int(r != t)
    loss -= (d-e)*H + 2*e*R
    if r != y:
        loss += s - T + R*(1+(b == y)) - J(r,b)
    if r != t:
        loss += s - T + R*(1+(a == t)) - J(a,r)
    tied = ((r == y and a != t and b in (y,a)) or
            (r == t and b != y and a in (t,b)))
    assert loss >= gap and (loss == gap) == tied
    return M-loss, "split" if tied else "other"
