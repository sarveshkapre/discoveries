"""Enclose individual ranked moments with integer polynomial comparisons.

All function fitting is untrusted. The bounds depend only on the resulting
integer coefficients. Python 3.11 or newer, standard library only.
"""
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from functools import cache
from math import comb, cos, factorial, pi

UNIT = 10**18


def candidates(s, count, degree):
    """Suggest Q_j by interpolation. Rounding, nodes and solver need no trust."""
    with localcontext() as ctx:
        ctx.prec = 66
        p = Decimal(s.numerator) / s.denominator
        n = degree + 1
        grid = [Decimal(str(.5 + .5*cos(pi*(i+.5)/n))) for i in range(n)]
        rhs = [Decimal(1)]*n
        basis = [[x**k*(p+k+(1+x)**(-p-k)) for k in range(n)] for x in grid]
        shift = [[(1+x)**(-p)*(x/(1+x))**k for k in range(n)] for x in grid]
        for _ in range(count):
            mat = [row + [b] for row, b in zip(basis, rhs)]
            for i in range(n):
                j = max(range(i, n), key=lambda j: abs(mat[j][i]))
                mat[i], mat[j] = mat[j], mat[i]
                mat[i] = [v/mat[i][i] for v in mat[i]]
                for j in range(n):
                    if j != i:
                        mat[j] = [a - mat[j][i]*b for a, b in zip(mat[j], mat[i])]
            coeff = [r[-1] for r in mat]
            rhs = [sum(a*b for a, b in zip(row, coeff)) for row in shift]
            yield [round(x*UNIT) for x in coeff]


def basis(m, n, k):
    """Coefficients of t^k (1+t)^m (1+2t)^n."""
    out = [0]*(m+n+k+1)
    for i in range(m+1):
        for j in range(n+1):
            out[k+i+j] += comb(m, i)*comb(n, j)*2**j
    return out


def matrices(s, m, trunc):
    """Clear denominators once and reuse the two linear maps at each rank."""
    assert 0 < s < 1 and trunc >= 1
    n = m + trunc
    u, v = s.numerator, s.denominator
    scale = factorial(trunc)*v**trunc
    # (1-y)^s truncated after y^trunc, multiplied by scale.
    c = [scale]
    for j in range(1, trunc+1):
        a, b = divmod(c[-1]*((j-1)*v-u), v*j)
        assert b == 0
        c.append(a)
    # D=(1+t)^m(1+2t)^n, x=t/(1+t), y=x/(1+x)=t/(1+2t).
    y = [basis(m, n-k, k) for k in range(n+1)]
    denom = [scale*UNIT*w for w in y[0]]
    left = [[x*((u+i*v)*scale//v) for x in basis(m-i, n, i)] for i in range(m+1)]
    right = [[sum(c[j]*y[i+j][k] for j in range(trunc+1))
              for k in range(m+n+1)] for i in range(m+1)]
    return left, right, denom


def verify(s, rows, trunc):
    """Exact intervals for E[P_i^s] in decreasing order of P_i, starting at i=1."""
    assert rows and all(len(row) == len(rows[0]) for row in rows)
    assert all(type(entry) is int for row in rows for entry in row)
    left, right, denom = matrices(s, len(rows[0])-1, trunc)
    assert min(denom) > 0
    old = [0]*len(rows[0])
    error = Q(0)
    for j, coeff in enumerate(rows):
        diff = [x-y for x, y in zip(coeff, old)]
        residual = [sum(x*a[k]+y*b[k] for x, y, a, b in zip(coeff, diff, left, right))
                    - (w if j == 0 else 0) for k, w in enumerate(denom)]
        # Coefficient ratios bound the quotient on 0 <= t < infinity.
        error += max(Q(abs(x), w) for x, w in zip(residual, denom))
        # Unused binomial series on 0 <= y <= 1/2. Each coefficient has modulus <= 1.
        error += Q(sum(map(abs, diff)), UNIT*2**trunc)
        centre = Q(sum(coeff), UNIT)
        lo, hi = max(Q(0), centre-error), min(Q(1), centre+error)
        assert lo <= hi
        yield lo, hi
        old = coeff


@cache
def moments(s, count, degree, trunc):
    return tuple(verify(s, list(candidates(s, count, degree)), trunc))


def bracket(s, count, degree, trunc, *, tail=False):
    a = moments(s, count, degree, trunc)
    lo = sum(x*x for x, _ in a)
    hi = sum(y*y for _, y in a)
    if tail:
        # The expectation of the full power sum is 1/s.
        rest = 1/s - sum(x for x, _ in a)
        assert rest >= 0
        hi += rest*rest
    return lo, hi


def run():
    cases = [
        ('0.45', 4, 5, 20, False, '<'), ('0.45', 5, 5, 20, False, '>'),
        ('0.46', 5, 5, 20, False, '<'), ('0.46', 6, 5, 20, False, '>'),
        ('0.46391444', 32, 16, 44, True, '>'), ('0.463914445', 32, 16, 44, True, '<'),
    ]
    for value, n, degree, k, tail, sign in cases:
        lo, hi = bracket(Q(value), n, degree, k, tail=tail)
        assert lo > 1 if sign == '>' else hi < 1
        print(f"s={value}, ranks={'all' if tail else n}, gain {sign} 1. "
              f"Rounded enclosure endpoints {float(lo):.12f}, {float(hi):.12f}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    run()
