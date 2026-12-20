"""Exact four-test cover for the gap region specified in four-test-region.md."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd, lcm, prod

SUPPORTS = (
    (0, 1, 600, 2, 609, 610, 3, 622, 623),
    (0, 1, 300, 2, 301, 302, 3, 311, 312),
    (0, 1, 50000, 7500, 50003, 50035, 7501, 50040, 50041),
    (0, 1, 2400, 12, 2422, 2423, 765, 3195, 3196),
)
REFERENCE = (0, 1, 12, 2, 13, 14, 3, 15, 16)
TERMS = [term for start in (0, 3, 6)
         for term in combinations_with_replacement(range(start, start+3), 3)]
MULT = (1, 3, 3, 3, 6, 3, 1, 3, 3, 1)*3
# The normalized log of each pair is log A + n log B. Each of A and B
# is the product of two height ratios, read left to right in this table.
HEIGHT_RATIOS = (
    ((0, 3), (7, 2), (4, 2), (3, 6)),
    ((0, 2), (9, 5), (4, 2), (5, 8)),
    ((13, 15), (19, 17), (17, 16), (14, 15)),
    ((23, 25), (29, 27), (27, 26), (24, 25)),
)
# Inside each of these equally spaced blocks, m_i times the internal
# distance product is constant. Verify this before using the cancellation.
BLOCKS = ((0, 1, 3, 6), (2, 4, 7), (5, 8),
          (13, 14, 15), (16, 17, 18, 19), (23, 24, 25), (26, 27, 28, 29))
PROJECTED = ((0, 2, 4), (3, 6, 7), (5, 8, 9), (13, 16, 17),
             (14, 15, 19), (23, 26, 27), (24, 25, 29))
T = lcm(*(x[2] for x in SUPPORTS))
NORMALIZED = [tuple(v*(T//x[2]) for v in x) for x in SUPPORTS]

# Fixed-point lower bounds for natural logs. For y in [1,2], set
# u=(y-1)/(y+1). log y = 2*(u + u^3/3 + ...), a positive series.
GAP_FACTOR = Fraction(101, 99)  # +/- 1% on each consecutive power gap
UNIT = 1 << 55
LENGTH = 16
u = Fraction(1, 3)
partial = 2*sum(u**(2*j+1)/(2*j+1) for j in range(LENGTH))
tail_bound = 2*u**(2*LENGTH+1)/((2*LENGTH+1)*(1-u*u))
LOG2_LO = int(UNIT*partial)
LOG2_HI = 1+int(UNIT*(partial+tail_bound))


@lru_cache(maxsize=40000)
def log_lower(a, b):
    """Return an integer <= UNIT * log(a/b), with all operations exact."""
    k = a.bit_length()-b.bit_length()
    if k >= 0:
        b <<= k
    else:
        a <<= -k
    if a < b:
        a <<= 1
        k -= 1
    assert b <= a <= 2*b
    u = UNIT*(a-b)//(a+b)
    square = u*u//UNIT
    power = u
    lower = 0
    for j in range(LENGTH):
        lower += 2*(power//(2*j+1))
        power = power*square//UNIT
        if not power:
            break
    return lower + k*(LOG2_LO if k >= 0 else LOG2_HI)


def powers(x):
    return tuple(sum(x[k] for k in term) for term in TERMS)


def verify_product_identities():
    # After clearing the positive short gap, every weight is a linear form
    # in the nine inputs. Checking the coordinate vectors proves the identity
    # for arbitrary exponents, including exponent shapes outside the hull.
    for i in range(9):
        x = [int(j == i) for j in range(9)]
        e = powers(x)
        s = x[1]-x[0]
        t = x[2]-x[0]
        scales = ((s, t), (s, t), (x[5]-x[4], x[5]-x[3]),
                  (x[8]-x[7], x[8]-x[6]))
        for rows, ratios, (short, span) in zip(((0,1),(0,2),(3,4),(5,6)),
                                                HEIGHT_RATIOS, scales):
            raw = [0]*30
            for k in rows:
                a, b, c = PROJECTED[k]
                raw[a] += e[c]-e[b]
                raw[b] -= e[c]-e[a]
                raw[c] += e[b]-e[a]
            converted = [0]*30
            for (a, b), weight in zip(ratios, (short, short, span, span)):
                converted[a] += weight
                converted[b] -= weight
            assert raw == converted
            assert all(sum(w*term.count(j) for w, term in zip(raw, TERMS)) == 0
                       for j in range(9))
        for block in BLOCKS:
            assert len({e[b]-e[a] for a, b in zip(block, block[1:])}) == 1
    for block in BLOCKS:
        assert len({MULT[i]*factorial(k)*factorial(len(block)-1-k)
                    for k, i in enumerate(block)}) == 1


def verify_signs():
    ref = powers(REFERENCE)
    order = sorted(range(30), key=ref.__getitem__)
    candidates = []
    for mask in range(512):
        signs = [(-1)**sum((mask>>k)&1 for k in term) for term in TERMS]
        changes = sum(signs[a] != signs[b] for a, b in zip(order, order[1:]))
        if changes >= 28:
            candidates.append((mask, changes))
            for row in PROJECTED:
                s = [signs[i]*prod(1 if ref[i] > ref[j] else -1
                                   for j in range(30) if j not in row) for i in row]
                assert s[0] == -s[1] == s[2]
    assert candidates == [(210, 28), (301, 28)]
    for x in NORMALIZED:
        e = powers(x)
        assert all(e[i] < e[j] for i, j in zip(order, order[1:]))


def ratio_factors(e, i, j):
    block = next((g for g in BLOCKS if i in g and j in g), None)
    skip = block or (i, j)
    fixed = 0 if block else log_lower(MULT[i], MULT[j])
    factors = [fixed]
    hi, lo = GAP_FACTOR.numerator, GAP_FACTOR.denominator
    for k, z in enumerate(e):
        if k in skip:
            continue
        a, b = abs(e[i]-z), abs(e[j]-z)
        if (e[i]-z)*(e[j]-z) < 0:
            lower = log_lower(lo*a, hi*b)
        elif a >= b:
            # The factor is 1+(a-b)/b; a-b is also a power difference.
            lower = log_lower(hi*b+lo*(a-b), hi*b)
        else:
            # The factor is 1/(1+(b-a)/a).
            lower = log_lower(lo*a, lo*a+hi*(b-a))
        factors.append(lower)
    return tuple(factors)


@lru_cache(maxsize=8000)
def vertex_data(v):
    # v is a nonnegative integer vector of homogeneous barycentric coordinates.
    x = tuple(sum(w*p[i] for w, p in zip(v, NORMALIZED)) for i in range(9))
    e = powers(x)
    n = (Fraction(x[2], x[1]), Fraction(x[2], x[1]),
         Fraction(x[5]-x[3], x[5]-x[4]), Fraction(x[8]-x[6], x[8]-x[7]))
    data = []
    for pairs, weight in zip(HEIGHT_RATIOS, n):
        a, b, c, d = (ratio_factors(e, i, j) for i, j in pairs)
        data.append((a+b, c+d, weight))
    return data


def lower_bounds(vertices):
    data = [vertex_data(v) for v in vertices]
    bounds = []
    for parts in zip(*data):
        a, b, n = zip(*parts)
        # A positive linear-fractional function on a simplex lies between
        # its values at the vertices. Apply this factor by factor.
        lo_a = sum(map(min, zip(*a)))
        lo_b = sum(map(min, zip(*b)))
        weight = min(n)/GAP_FACTOR if lo_b >= 0 else max(n)*GAP_FACTOR
        bounds.append(lo_a + weight*lo_b)
    return bounds


def midpoint(a, b):
    result = tuple(sum(b)*i+sum(a)*j for i, j in zip(a, b))
    divisor = gcd(*result)
    return tuple(x//divisor for x in result)


def edge_length(a, b):
    m, n = sum(a), sum(b)
    return Fraction(sum((n*i-m*j)**2 for i, j in zip(a, b)), (m*n)**2)


def verify_cover():
    vertices = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    cells = [(vertices, 0)]
    leaves = [0]*4
    max_depth = 0
    while cells:
        vertices, depth = cells.pop()
        bounds = lower_bounds(vertices)
        winner = max(range(4), key=bounds.__getitem__)
        if bounds[winner] > 0:
            leaves[winner] += 1
            max_depth = max(depth, max_depth)
            continue
        if depth >= 40:
            raise ValueError("Encountered an uncertified cell")
        _, i, j = max((edge_length(vertices[i], vertices[j]), i, j)
                      for i, j in combinations(range(4), 2))
        mid = midpoint(vertices[i], vertices[j])
        for end in (i, j):
            child = vertices.copy()
            child[end] = mid
            cells.append((child, depth+1))
    print(f"Certified {sum(leaves)} tetrahedra, split depth {max_depth}.")
    print(f"Cells certified by products 1 through 4: {leaves}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    verify_product_identities()
    verify_signs()
    verify_cover()
