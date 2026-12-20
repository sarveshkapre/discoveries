"""Exact bounds for the contribution of the fifth and sixth terms.

Python 3.10+, no dependencies. Each cell is the convex hull of its
listed vertices. A cell is discarded only on a proved score bound
or a strict collision valid on the entire cell. All numbers are exact.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def add(*rows):
    return tuple(map(sum, zip(*rows, strict=True)))


def primitive(row):
    d = gcd(*row) or 1
    return tuple(x//d for x in row)


# A vertex is a tuple of integer numerators followed by a positive
# denominator. Its bit mask records every input inequality tight there.
def box(a, b):
    assert all(x < y for x, y in zip(a, b, strict=True))
    return [(v+(1,), sum(1 << (2*i + int(x == b[i])) for i, x in enumerate(v)))
            for v in product(*zip(a, b))]


def cut(V, row):
    """Intersect the polytope with row <= 0, retaining all vertices."""
    if not V:
        return []
    s = [dot(v, row) for v, _ in V]
    if max(s) <= 0:
        return V
    if min(s) > 0:
        return []
    mark = 1 << max(m.bit_length() for v, m in V)
    out = [(v, m if t < 0 else m | mark)
           for (v, m), t in zip(V, s) if t <= 0]
    for i, a in enumerate(s):
        if a >= 0:
            continue
        v, m = V[i]
        for j, b in enumerate(s):
            if b <= 0:
                continue
            w, n = V[j]
            # An edge has at least dimension-1 independent active
            # constraints. Its minimal common face has no third vertex.
            f = m & n
            if f.bit_count() < len(v)-2:
                continue
            if any(k != i and k != j and z & f == f
                   for k, (_, z) in enumerate(V)):
                continue
            u = primitive(tuple(b*x-a*y for x, y in zip(v, w)))
            assert u[-1] > 0 and dot(u, row) == 0
            out.append((u, f | mark))
    assert len(out) == len(set(v for v, m in out))
    return out


def times_interval(V):
    mark = 1 << max(m.bit_length() for v, m in V)
    return [(v[:-1]+(u*v[-1], v[-1]), m | (mark << i))
            for v, m in V for i, u in enumerate([0, 24])]


# Coordinates x,y,z,t,q are in units of 1/24. A point (j,i,l,k)
# lies in layer j. The three old generators are (1,0,0),
# (1/2,1/2,0) and (1/2+q,q,1/2) in the original units.
def coords(point):
    j, i, l, k = point
    assert j >= 0
    return [(j, 0, 0, 0, k, 24*i+12*(l+k)),
            (0, j, 0, 0, k, 12*l),
            (0, 0, j, 0, 0, 12*k),
            (0, 0, 0, j, 0, 0)]


@lru_cache(maxsize=2000)
def averaged(points):
    """At least one returned form is nonpositive for a legal row."""
    n = len(points)
    assert len(set(points)) == n
    assert min(p[0] for p in points) == 0 < max(p[0] for p in points)
    C = list(zip(*(coords(p) for p in points)))
    # Sum the rooms before truncation, subtract 1, and translate
    # each of the three horizontal minima to zero. This is a minimum
    # over the n^3 possible choices of the three minima.
    L = add((0, 0, 0, 0, 0, 24*(n-1)),
            tuple(-v for v in add(*(a for col in C for a in col))))
    return sorted({primitive(add(L, tuple(n*v for v in add(*choice))))
                   for choice in product(*(set(col) for col in C[:3]))})


def project(v, fixed):
    # For the full test the variables are x,y,z,t,q,u. If q is fixed
    # we instead use x,y,z,t,c,u, with c the free fifth phase.
    q = v[4] if fixed is None else fixed*v[-1]
    return v[:4]+(q, v[-1])


def lift(row, full, fixed):
    q, C = row[-2:]
    if fixed is not None:
        C += q*fixed
        q = 0
    return row[:4]+(q,)+(0,)*int(full)+(C,)


def strict(points, g, fixed):
    """Check g+1 points without averaging the first coordinate.

    A string (p,a,n) means n successive first coordinates, starting
    with the shift a. The other coordinates are specified by p.
    """
    assert len({p for p, a, n in points}) == len(points)
    assert sum(n for p, a, n in points) == g+1
    assert all(n > 0 for p, a, n in points)
    assert min(p[0] for p, a, n in points) == 0
    assert max(p[0] for p, a, n in points) > 0
    columns = [[] for i in range(5)]
    # Switch to units of 1/(24g) in all five coordinates.
    for p, a, n in points:
        for i, row in enumerate(coords(p)):
            columns[i].append(tuple(g*r for r in lift(row, True, fixed)))
        # Phase of K4 is zero. Phase of K5 is -g*q or the free c.
        k = -g*p[3] if fixed is None else p[3]
        columns[4].append((0, 0, 0, 0, k, p[0], 24*a))
    out = set()
    # Check the top of each string after subtracting all column
    # minima. The minimum height is zero. Other minima occur at bases.
    for i, (p, a, n) in enumerate(points):
        neg = tuple(-x for x in add(*(col[i] for col in columns)))
        end = add(neg, (0, 0, 0, 0, 0, 0, 24*(g+1-n)))
        for choices in product(*(set(columns[j]) for j in (0, 1, 2, 4))):
            out.add(primitive(add(end, *choices)))
    return sorted(out)


# The functions between here and certify only propose small witnesses
# at a vertex. Completeness of these heuristic lists is unnecessary.
def candidates(v):
    x, y, z, t, q, D = v
    H = 24*D
    K = H//2
    for j in range(1+(H-1)//t):
        for k in range((-H-j*z)//K+1, (H-j*z-j*t-1)//K+1):
            zz = k*K+j*z
            yy = j*y+k*q
            left = H+min(0, zz)
            right = H-j*t-max(0, zz)
            for l in range((-left-yy)//K+1, (right-yy-1)//K+1):
                Y = yy+l*K
                X = j*x+k*(K+q)+l*K
                lo = (-left-min(0, Y)-X)//H+1
                hi = (right-max(0, Y)-X-1)//H
                for i in range(lo, hi+1):
                    yield (j, i, l, k), i*H+X, Y, zz, j*t


def shifts(A, H):
    # Move each minimum to zero, starting from the last coordinate.
    for z0 in sorted({z for p, x, y, z, t in A if z <= 0}):
        Y = [(p, x, y, z-z0+t) for p, x, y, z, t in A
             if z0 <= z and z-z0+t < H]
        for y0 in sorted({y for p, x, y, u in Y if y <= 0}):
            if y0+z0 <= -H:
                continue
            X = [(p, x, y-y0+u) for p, x, y, u in Y
                 if y0 <= y and y-y0+u < H]
            for x0 in sorted({x for p, x, u in X if x <= 0}):
                if x0+y0+z0 <= -H:
                    continue
                yield [(H-x+x0-u, p) for p, x, u in X
                       if x0 <= x and x-x0+u < H]


def suggested(v):
    H = 24*v[-1]
    A = list(candidates(v))
    for p, x, y, z, t in A:
        if t > 0 and abs(x)+abs(y)+abs(z)+t < H:
            yield ((0, 0, 0, 0), p)
    for pts in shifts(A, H):
        if len(pts) < 3 or sum(L for L, p in pts) <= H:
            continue
        left = sorted(pts, reverse=True)
        while left and sum(L for L, p in left) > H:
            rows = tuple(sorted(p for L, p in left))
            if len(rows) >= 3 and rows[0][0] == 0 < rows[-1][0]:
                yield rows
            left.pop()


def strings(w, g, fixed):
    v = project(w, fixed)
    H = 24*w[-1]
    phase = -g*w[4] if fixed is None else w[4]
    for Q in shifts(list(candidates(v)), H):
        pts = [(L*g, p, p[0]*w[5]+p[3]*phase) for L, p in Q]
        if sum((L+H-1)//H for L, p, c in pts) <= g:
            continue
        for ref in sorted({c % H for L, p, c in pts}):
            K = []
            for L, p, c in pts:
                u, d = divmod(c-ref, H)
                n = (L-d+H-1)//H
                if n > 0:
                    K.append(((L-d-1) % H, p, -u, n))
            k = sum(n for r, p, a, n in K)-g-1
            if k < 0:
                continue
            O = []
            for r, p, i, n in sorted(K):
                s = min(k, n-1)
                O.append((p, i, n-s))
                k -= s
            if k == 0 and min(p[0] for p, i, n in O) == 0 < max(p[0] for p, i, n in O):
                yield tuple(O)


def score(v):
    x, y, z, t, q, D = v
    return F(24*D, t)-F(q, 6*D)


def certify(bound, g=None, lo=6, hi=9, fixed=None):
    """Prove 1/t - 4q <= bound on the stated domain, t >= 1/4."""
    assert F(8, 3)-1 < bound or g == 4
    # A larger height already gives a sufficient upper bound.
    top = 10 if g == 4 else 9
    assert F(24, top)-1 <= bound
    V = box((0, 0, 0, 6, 0 if fixed else 6),
            (24, 12, 12, top, 24 if fixed else 9))
    if fixed is None:
        for a, c in ((-1, F(lo)), (1, -F(hi))):
            V = cut(V, (0, 0, 0, 0, a*c.denominator, c.numerator))
    assert V
    counts = [0, 0]

    def visit(V, full):
        if not V:
            return
        counts[int(full)] += 1
        # The score is convex for t > 0. Every value on a cell
        # is bounded by its largest value on a vertex.
        value, w = max((score(project(w, fixed)), w) for w, mask in V)
        if value <= bound:
            return
        v = project(w, fixed)

        def proposals():
            for pts in sorted(set(suggested(v))):
                yield [lift(r, full, fixed) for r in averaged(pts)]
            if full:
                for pts in strings(w, g, fixed):
                    yield strict(pts, g, fixed)

        options = []
        for rows in proposals():
            assert rows and min(dot(w, r) for r in rows) > 0
            # Some inequality must hold. Ignore impossible options.
            R = [r for r in rows if any(dot(u, r) <= 0 for u, _ in V)]
            if not R:
                return
            if len(R) == 1:
                visit(cut(V, R[0]), full)
                return
            options.append((len(R), -min(dot(w, r) for r in R), R))
        if not options:
            assert g and not full, ("uncovered", bound, value, w)
            visit(times_interval(V), True)
            return
        # Earlier alternatives cover equality. Retain equality again
        # so all the subproblems are closed.
        R = min(options)[2]
        for r in R:
            visit(cut(V, r), full)
            V = cut(V, tuple(-x for x in r))

    if fixed is None:
        visit(V, False)
    else:
        visit(times_interval(V), True)
    print(g or 'any', fixed or (lo, hi), bound, *counts, flush=True)
    return counts


def main():
    # In the table all q bounds are given in units of 1/24.
    totals = [0, 0]
    for args in [(F(17, 7),), (F(29, 14), None, F(60, 7)),
                 (F(33, 14), None, F(27, 4)),
                 (F(33, 14), 14, 6, F(27, 4)),
                 (F(39, 20), 4), (F(11, 5), 8),
                 (F(5, 3), 4, 6, 9, 6), (F(11, 5), 8, 6, 9, 6),
                 (F(11, 5), None, 9, 9)]:
        totals = list(add(totals, certify(*args)))
    print('Projected and full cells', *totals)


if __name__ == '__main__':
    main()
