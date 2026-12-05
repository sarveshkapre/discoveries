"""Recompute the integer-polynomial certificates and the sharpness witness."""
from collections import defaultdict
from itertools import combinations
from math import prod


class Polynomial:
    """Sparse integer polynomial in four variables."""
    def __init__(self, terms):
        self.terms = terms

    @staticmethod
    def from_value(value):
        if isinstance(value, Polynomial):
            return value
        return Polynomial({(0, 0, 0, 0): value})

    def __add__(self, other):
        terms = self.terms.copy()
        for power, coefficient in self.from_value(other).terms.items():
            terms[power] = terms.get(power, 0) + coefficient
        return Polynomial({power: c for power, c in terms.items() if c})

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({power: -c for power, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-self.from_value(other))

    def __rsub__(self, other):
        return self.from_value(other) + (-self)

    def __mul__(self, other):
        terms = defaultdict(int)
        for (i, j, k, l), c in self.terms.items():
            for (m, n, p, q), d in self.from_value(other).terms.items():
                terms[i+m, j+n, k+p, l+q] += c*d
        return Polynomial({power: c for power, c in terms.items() if c})

    __rmul__ = __mul__

    def __pow__(self, exponent):
        return prod([self] * exponent)


def up(u, v, d, j):
    return (d+j)*(d+j-u)*(d+j-v)


def down(u, v, d, j):
    return (d-j)*(d+u-j)*(d+v-j)


def outer_left(u, v, d):
    return (d+v)**2 * (d+u)*(d+v-u)


def outer_right(u, v, d):
    return (d-v)**2 * (d+u-v)*(d-u)


def high(u, v, a, b):
    return (
        a*(a+b+v)*outer_left(u, v, b)*up(u, v, a, 0)*up(u, v, a+b, v)
        - (a+v)*(a+b)*outer_right(u, v, b)*up(u, v, a, v)*up(u, v, a+b, 0)
    )


def low_twice(x, u, v, a, b):
    """Four times the outer-rectangle difference at s = x/2."""
    return (
        x*(x+2*(a+v))*outer_left(u, v, a)*down(u, v, a+b, 0)*down(u, v, b, v)
        - (x+2*v)*(x+2*a)*outer_right(u, v, a)*down(u, v, a+b, v)*down(u, v, b, 0)
    )


def reduced_inner(u, v, a, b):
    w, c = v-u, a+b
    left = (a+v)*(a-u)*(a+w)**2*(c-u)*(c+w)*(b-v)*(b-w)
    right = (a+u)*(a-v)*(a-w)**2*(c-v)*(c-w)*(b-u)*(b+w)
    return left, right


def high_inner(u, v, a, b):
    w, c = v-u, a+b
    return (
        (a+u)**2*(a-w)*(b-u)*(b+w)*(c+v)**2*(c+w)*(b+v)*(b+w)
        - (a+v)**2*(a+w)*(b-v)*(b-w)*(c+u)**2*(c-w)*(b+u)*(b-w)
    )


def cubic_terms(u, v, a, b):
    w, c = v-u, a+b
    numer = (a+u+v)*(a-u)*(a-v)
    denom = a*(a-w)*(a+w)
    yield v*(a-u)*numer*(c-u)*(c+w)*(b+u)*(b+v)*(b-v)*(b-w), (u, a, a+v)
    yield -w*a*denom*(c+u)*(c+v)*(b-u)*(b+w)*(b-v)*(b-w), (0, a+u, a+v)
    yield -u*(a-v)*numer*(c-v)*(c-w)*(b-u)*(b+w)*(b+u)*(b+v), (v, a+u, a)


def controls(u, v, g, b):
    values = tuple(cubic_terms(u, v, v+g, b))
    for k in range(4):
        subsets = tuple(combinations(range(3), k))
        yield sum(
            coefficient * sum(
                prod(6*p + (g if i in indices else 0) for i, p in enumerate(offsets))
                for indices in subsets
            )
            for coefficient, offsets in values
        )


def certificates():
    x, y, z, t = (
        Polynomial({tuple(int(i == j) for j in range(4)): 1})
        for i in range(4)
    )
    u, v = x, x+y
    yield "Gap", high(u, v, v+z+t, v+2*z)
    yield "Offset", low_twice(z, u, v, v+z, v+2*z+t)

    a, b = v+z, v+2*z+t
    A, B = reduced_inner(u, v, a, b)
    yield "Slope 1", A-B
    yield "Slope 2", 7*(2*z**2*(A-B)+11*(u*(a+v)*A-v*(a+u)*B))+11*z*(u+2*v)*(A-B)

    u, v = x+y, x+y+z
    a, b = v+5*x, v+10*x+t
    A, B = reduced_inner(u, v, a, b)
    yield "Small u", u*(a+v)*A-v*(a+u)*B

    u, v, g = x, x+y, x+y+z
    for k, control in enumerate(controls(u, v, g, v+2*g+t)):
        yield f"Low {k}", control

    g, q = 5*(x+y+z), 1+t
    v = g*q*q
    yield "Near 1", high_inner(x, v, v+g, v+2*g+5*(x+y)*q)
    yield "Near 2", high_inner(x+y, v, v+g, v+2*g+5*x*q)

    g, q = 5*(x+y), 1+z
    v = g*q*q
    for k, control in enumerate(controls(x, v, g, v+2*g+g*(q+t))):
        yield f"Far {k}", control


def support_orders():
    cells = tuple((i, j) for i in range(3) for j in range(3))

    def extend(prefix):
        if len(prefix) == 9:
            yield prefix
        for i, j in cells:
            if (i, j) in prefix:
                continue
            if i and (i-1, j) not in prefix:
                continue
            if j and (i, j-1) not in prefix:
                continue
            yield from extend(prefix + ((i, j),))

    orders = list(extend(()))
    admissible = []
    for order in orders:
        rank = {cell: k for k, cell in enumerate(order)}
        if all(
            sum(rank[cell] for cell in ((0, 0), (i, 0), (0, j), (i, j))) % 2 == 0
            for i in (1, 2) for j in (1, 2)
        ):
            admissible.append(order)
    assert len(orders) == 42
    assert admissible == [cells, tuple((j, i) for i, j in cells)]
    print("42 orders; exactly row order and column order survive.")


def check_witness():
    denominator, scale = 10**12, 10**65
    f = [(46227877, denominator), (448900690055, -43365112862), (987294467927, 1397048929)]
    g = [(0, -1000331817298), (454650486655, -43584165131), (1454650486655, 109442842)]
    terms = [(0, denominator**2)] + [(a+b, c*d) for a, c in f for b, d in g]

    def multiply(bounds, other):
        return bounds[0]*other[0]//scale, -(-bounds[1]*other[1]//scale)

    def power(point, degree):
        result, factor = (scale, scale), (point, point)
        while degree:
            if degree & 1:
                result = multiply(result, factor)
            degree >>= 1
            if degree:
                factor = multiply(factor, factor)
        return result

    signs = []
    for i in range(9):
        point, remainder = divmod((19999999999997+6*i)*scale, 20000000000000)
        assert remainder == 0
        low = high = 0
        for degree, coefficient in terms:
            left, right = sorted(coefficient*n for n in power(point, degree))
            low += left
            high += right
        assert low > 0 or high < 0
        signs.append("+" if low > 0 else "-")
    assert "".join(signs) == "+-+-+-+-+"
    print("Hedanbaomi witness signs:", " ".join(signs))


if __name__ == "__main__":
    support_orders()
    for name, expression in certificates():
        assert expression.terms and min(expression.terms.values()) > 0, name
        print(f"{name}: {len(expression.terms)} positive coefficients, no negative coefficients")
    check_witness()
