"""Realize a normalized acyclic sink polynomial by integer cliques on a path.

Coefficients are in increasing degree. Only exact arithmetic is used.
For a non-normalized input, divide by its value at 1 before calling realize.
Python 3.10+, no additional packages.
"""
from fractions import Fraction as Q
from math import comb, gcd, lcm


def step(a, b, weight):
    """x b(x) - weight a(x)"""
    z = [Q(0), *b]
    for i, v in enumerate(a):
        z[i] -= weight*v
    return z


def forward(s):
    """Return the normalized polynomial and the penultimate continuant."""
    if not s or any(type(v) is not int or v <= 0 for v in s):
        raise ValueError("use positive integer clique sizes")
    p = [Q(1)] + [Q(b, a+b) for a, b in zip(s, s[1:])] + [Q(0)]
    a, b = [Q(1)], [Q(1)]
    g, h = [Q(1)], [Q(0), Q(1)]
    for left, right in zip(p, p[1:]):
        w = left*(1-right)
        c = b + [Q(0)]*(len(a)+1-len(b))
        for i, v in enumerate(a):
            c[i] -= w*v
            c[i+1] += w*v
        a, b = b, c
        g, h = h, step(g, h, w)
    return b, g


def realize(poly, n, minor=None):
    """Choose n=2k-1 or 2k for a degree k polynomial.

    With minor omitted use the monic derivative. With a monic parity-n
    interlacer of degree n, recover the corresponding primitive size vector.
    Invalid inputs raise ValueError.
    """
    if any(isinstance(x, float) for x in poly):
        raise ValueError("use exact coefficients")
    poly = list(map(Q, poly))
    k = len(poly)-1
    if (k < 1 or n not in (2*k-1, 2*k) or poly[0] or poly[1] <= 0
            or poly[-1] <= 0 or sum(poly) != 1):
        raise ValueError("check the degree, length, constant term and normalization")
    f = [Q(0)]*(n+2)
    for i, a in enumerate(poly):
        for j in range(i+1):
            f[n+1-2*j] += (-1)**j * a * comb(i, j)
    if minor is None:
        minor = [i*f[i]/(n+1) for i in range(1, n+2)]
    elif any(isinstance(x, float) for x in minor):
        raise ValueError("use an exact interlacer")
    minor = list(map(Q, minor))
    if len(minor) != n+1 or minor[-1] != 1 or any(minor[(n+1)%2::2]):
        raise ValueError("check the degree, parity and leading coefficient")
    p = [Q(0)]*(n+1)
    g = minor
    for j in range(n, 0, -1):
        # x g - f = w_j D_{j-1}
        r = step(f, g, Q(1))
        if r[-2:] != [0, 0] or r[-3] <= 0 or sum(g) <= 0:
            raise ValueError("positivity or interlacing test failed")
        p[j] = sum(f)/sum(g)
        if not (p[j] == 0 if j == n else 0 < p[j] < 1):
            raise ValueError("invalid probability")
        f, g = g, [a/r[-3] for a in r[:-2]]
    if g != [1] or f != [0, 1]:
        raise ValueError("wrong initial continuants")
    sizes = [Q(1)]
    for q in p[1:-1]:
        sizes.append(sizes[-1]*q/(1-q))
    scale = lcm(*(x.denominator for x in sizes))
    result = tuple(int(scale*x) for x in sizes)
    if gcd(*result) != 1 or forward(result) != (poly, minor):
        raise ArithmeticError("round trip failed")
    return result


if __name__ == "__main__":
    for target in ([0, 2, 1], [0, 1, 3, 1], [0, 8, 6, 1]):
        coeffs = [Q(x, sum(target)) for x in target]
        for k in (2*len(target)-3, 2*len(target)-2):
            print(target, "length", k, "sizes", realize(coeffs, k))
