"""Exact finite local checks for the first symmetrized strip map.

Every decision in the seam scan is affine in the phase e. The code stops
at the first comparison that is not constant on an open interval and
splits there. Attainable cut points are also checked. No floating point,
external packages, input files or unproved sampling assumptions.
"""

from dataclasses import dataclass
from fractions import Fraction as Fr
from itertools import combinations, product


@dataclass(frozen=True)
class Q:
    """a + b sqrt(2), with rational coefficients."""
    a: Fr = Fr(0)
    b: Fr = Fr(0)

    def __add__(self, other):
        v = lift(other)
        return Q(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        u, v = self, lift(other)
        return Q(u.a*v.a + 2*u.b*v.b, u.a*v.b + u.b*v.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        u = lift(other)
        d = u.a*u.a - 2*u.b*u.b
        return self * Q(Fr(u.a, d), Fr(-u.b, d))

    def __lt__(self, other):
        t = self - other
        if t.a >= 0:
            return t.b < 0 and t.a*t.a < 2*t.b*t.b
        return t.b <= 0 or t.a*t.a > 2*t.b*t.b

    def nearest(self):
        # Arguments in the local formula are small. Break ties upwards.
        k = 0
        while self < k - HALF:
            k -= 1
        while not self < k + HALF:
            k += 1
        return k


def lift(x):
    return x if isinstance(x, Q) else Q(Fr(x))


ZERO = Q()
HALF = Q(Fr(1, 2))
ROOT = Q(Fr(0), Fr(1))
C = ROOT / 2
A = ROOT - 1
U = ROOT + 1
OFFSETS = tuple(product(range(-1, 2), repeat=2))
SQUARE = ((0, 0), (1, 0), (1, 1), (0, 1))


def inspect(image):
    """Check injectivity, the PARI test, orientation and disjointness."""
    assert len(set(image.values())) == 9
    found = []
    for i, j in product((-1, 0), repeat=2):
        h = [image[i+x, j+y] for x, y in SQUARE]
        differences = {(abs(a-x), abs(b-y)) for (a, b), (x, y) in combinations(h, 2)}
        unit = (max(x for x, _ in h) - min(x for x, _ in h) == 1 and
                max(y for _, y in h) - min(y for _, y in h) == 1)
        assert (len(differences) == 3) == unit
        if unit:
            step = (h[1][0]-h[0][0], h[1][1]-h[0][1])
            assert step in ((1, 0), (0, 1))
            dx, dy = step
            x, y = h[0]
            assert h[2:] == [(x+dx-dy, y+dy+dx), (x-dy, y+dx)]
            found.append((i, j, step))
    assert len(found) <= 1
    return found


def intervals(radius, shifts):
    """All open bins of z where every nearest(z + shift) is constant."""
    cuts = {-radius, radius}
    for d in shifts:
        lo, hi = (d-radius).nearest()-1, (d+radius).nearest()+1
        for k in range(lo, hi+1):
            t = k + HALF - d
            if -radius < t < radius:
                cuts.add(t)
    ordered = sorted(cuts)
    return list(zip(ordered, ordered[1:]))


def plain():
    """Inside one sector use the phases e, d and E = e + sqrt(2) d."""
    first = intervals(HALF, [A*a for a in range(-1, 2)])
    second = intervals(HALF, [C*k for k in range(-2, 3)])
    third = intervals(U/2, [A*u for u in range(-3, 4)])
    count = 0
    for (el, eh), (dl, dh), (zl, zh) in product(first, second, third):
        if not (el + ROOT*dl < zh and zl < eh + ROOT*dh):
            continue
        e, d, z = (el+eh)/2, (dl+dh)/2, (zl+zh)/2
        frame = {}
        for a, b in OFFSETS:
            k = b + (e+A*a).nearest()
            u = a - (d+C*k).nearest()
            assert abs(k) <= 2 and abs(u) <= 3
            frame[a, b] = u, k + (z+A*u).nearest()
        inspect(frame)
        count += 1
    return count


class Cut(Exception):
    pass


class Phase:
    """Certify each rounding or sign test throughout (lo, hi)."""

    def __init__(self, lo, hi):
        self.lo = lo
        self.hi = hi
        self.e = (lo+hi)/2

    def check_root(self, slope, intercept):
        x = -lift(intercept) / slope
        if self.lo < x < self.hi:
            raise Cut(x)

    def negative(self, slope, intercept):
        self.check_root(slope, intercept)
        return slope*self.e + intercept < ZERO

    def nearest(self, slope, intercept):
        k = (slope*self.e + intercept).nearest()
        self.check_root(slope, intercept-k-HALF)
        self.check_root(slope, intercept-k+HALF)
        return k

    def plus(self, a, b):
        """K(i+a, j+b) relative to (j, i), where j = round(A i)."""
        if self.negative(-1, b-A*a):
            k = b + self.nearest(1, A*a)
            u = a - self.nearest(-U, C*k)
            return u, k + self.nearest(-U, A*u)
        k = -a + self.nearest(-U, A*b)
        u = b - self.nearest(U, C*k)
        return -k - self.nearest(1, A*u), u

    def minus(self, a, b):
        """K(i+a, -j+b) relative to (i, j)."""
        k = b + self.nearest(1, A*a)
        u = a - (C*k).nearest()
        return u, k + self.nearest(1, A*u)

    def verify(self):
        top = {(a, b): self.plus(a, b) for a in range(-1, 2) for b in range(-2, 3)}
        bottom = {p: self.minus(*p) for p in OFFSETS}
        for shift in (-1, 1):
            inspect({(a, b): top[a, b+shift] for a, b in OFFSETS})
        up = inspect({p: top[p] for p in OFFSETS})
        down = inspect(bottom)
        assert bottom[0, 0] == (0, 0)
        delta = HALF - A
        if self.negative(-1, delta):
            assert down == [(0, -1, (0, 1))]
        elif self.negative(1, delta):
            assert down == [(-1, 0, (0, 1))]
        else:
            assert not up and not down and top[0, 0] == (0, 0)


def seam():
    pending = [(-HALF, HALF)]
    cuts = set()
    leaves = 0
    while pending:
        lo, hi = pending.pop()
        try:
            Phase(lo, hi).verify()
            leaves += 1
        except Cut as split:
            x, = split.args
            assert lo < x < hi
            cuts.add(x)
            pending.extend(((lo, x), (x, hi)))
    hits = []
    for e in cuts:
        # e = (sqrt(2) - 1)i - j forces i = e.b and j = -e.a - e.b.
        if e.b.denominator == 1 and e.a.denominator == 1 and e.b >= 3:
            Phase(e, e).verify()
            hits.append(int(e.b))
    assert leaves == len(cuts)+1
    return leaves, sorted(hits)


def direct(i, j):
    """Small coordinates, with neither a phase nor a sector assumption."""
    plain_sector = ((j-A*i < ZERO) != (i+A*j < ZERO))
    x, y = (i, j) if plain_sector else (j, -i)
    k = y + (A*x).nearest()
    u = x - (C*k).nearest()
    v = k + (A*u).nearest()
    return (u, v) if plain_sector else (-v, u)


def small():
    for i, j in product(range(-3, 4), repeat=2):
        frame = {(a, b): direct(i+a, j+b) for a, b in OFFSETS}
        inspect(frame)
    # The two nonzero candidates for an axial exceptional step with i<3.
    for i, j in ((1, 0), (2, 1)):
        frame = {(a, b): direct(i+a, -j+b) for a, b in OFFSETS}
        cells = inspect(frame)
        if not cells:
            assert frame[0, 0] != (i, j)
            continue
        x, y, _ = cells[0]
        corners = [(x+a, y+b) for a, b in SQUARE]
        costs = []
        for s in range(4):
            distances = []
            for t, (a, b) in enumerate(corners):
                u, v = frame[corners[(t+s) % 4]]
                r = u - C*(i+a+j-b)
                z = v - C*(i+a-j+b)
                distances.append(r*r + z*z)
            costs.append(max(distances))
        shift, = (t for t, d in enumerate(costs) if d == min(costs))
        image = frame[corners[(corners.index((0, 0))+shift) % 4]]
        assert image != (i, j)
    print("Checked 49 small neighborhoods and both small seam cases")


if __name__ == "__main__":
    small()
    print("Plain phase boxes:", plain())
    print("Seam intervals, attainable cut abscissas:", seam())
