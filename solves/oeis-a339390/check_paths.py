"""Exact check of the differential certificate and independent path counts."""

from itertools import product, zip_longest
from pathlib import Path
from sys import argv


class Poly(tuple):
    """Integer coefficients in ascending degree. The empty tuple is zero."""

    def __new__(cls, x):
        c = [x] if isinstance(x, int) else list(x)
        while c and c[-1] == 0:
            c.pop()
        return tuple.__new__(cls, c)

    def __add__(self, other):
        return Poly(a + b for a, b in zip_longest(self, Poly(other), fillvalue=0))

    __radd__ = __add__

    def __neg__(self):
        return Poly(-c for c in self)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = Poly(other)
        result = [0] * (len(self) + len(other))
        for i, a in enumerate(self):
            for j, b in enumerate(other):
                result[i + j] += a * b
        return Poly(result)

    __rmul__ = __mul__

    def __pow__(self, n):
        result = Poly(1)
        for _ in range(n):
            result *= self
        return result

    def theta(self):
        return Poly(i * c for i, c in enumerate(self))


def coefficients(n):
    """The first coefficient multiplies a(n), followed by the signed RHS."""
    return [
        (3*n-4)*(3*n-7)*n**2,
        (3*n-7)*(3*n-2)*(30*n**2-50*n+13),
        -(3*n-2)*(3*n-5),
        -(45*n**4-300*n**3+677*n**2-560*n+108),
        (3*n-2)*(3*n-11),
        (3*n-1)*(9*n**3-75*n**2+197*n-154),
        (3*n-1)*(3*n-4)*(n-4)**2,
    ]


def annihilator():
    """Check both components of the differential operator as polynomials."""
    z = Poly([0, 1])
    u = 1 - z - z**2
    v = u**3 - 27*z
    t = u - 3*u.theta()
    d = u*v
    a, b = v, Poly(0)
    derivatives = []
    for r in range(5):
        # theta^r F = (a H + b theta_x H) / d^(r+1).
        derivatives.append((a * d**(4-r), b * d**(4-r)))
        m = r + 1
        a, b = (d*a.theta() - m*d.theta()*a + 6*z*t*b,
                d*b.theta() - m*d.theta()*b + t*v*a + 27*z*t*b)

    for component in range(2):
        remainder = Poly(0)
        for j in range(7):
            op = coefficients(z + j)[j]
            assert len(op) <= 5
            for r, c in enumerate(op):
                sign = 1 if j == 0 else -1
                remainder += sign * c * z**j * derivatives[r][component]
        assert not remainder, remainder


def paths(limit):
    """The literal five-step rule. No use of the recurrence."""
    steps = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (2, 2, 2)]
    dp = {}
    for i, j, k in product(range(limit + 1), repeat=3):
        dp[i, j, k] = int(i == j == k == 0) + sum(
            dp.get((i-x, j-y, k-z), 0) for x, y, z in steps
        )
    return [dp[i, i, i] for i in range(limit + 1)]


def check(values):
    assert values[:10] == [1, 7, 116, 2397, 54845, 1329644, 33464881,
                           864627351, 22776683200, 609024723535]
    for n in range(6, len(values)):
        p = coefficients(n)
        assert p[0]*values[n] == sum(p[j]*values[n-j] for j in range(1, 7))
    for n in range(1, len(values)-1):
        assert values[n]**2 < values[n-1]*values[n+1]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O for certificate checks")
    annihilator()
    direct = paths(48)
    check(direct)
    print("Zero residuals in Z[z]. Direct enumeration agrees through n = 48.")
    if len(argv) == 2:
        table = []
        for line in Path(argv[1]).read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                i, value = map(int, line.split())
                assert i == len(table)
                table.append(value)
        assert table[:len(direct)] == direct
        check(table)
        print(f"Verified {len(table)} table entries.")
