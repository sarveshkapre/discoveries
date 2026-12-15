"""Rational three-block decoder controls. Run with python3 -I; no dependencies."""
from itertools import combinations_with_replacement
from fractions import Fraction
from math import lcm, prod


def walsh(values):
    n = len(values)
    return [sum(v * (-1) ** ((s & t).bit_count() % 2) for s, v in enumerate(values))
            for t in range(n)]


def modular_det(rows, p):
    a = [[value % p for value in row] for row in rows]
    result = 1
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            result = -result
        base = a[i]
        result = result * base[i] % p
        inv = pow(base[i], -1, p)
        for j in range(i + 1, len(a)):
            scale = a[j][i] * inv % p
            if scale:
                for k in range(i + 1, len(a)):
                    a[j][k] = (a[j][k] - scale * base[k]) % p
                a[j][i] = 0
    return result % p


def integer_det(rows):
    a = [row.copy() for row in rows]
    previous = sign = 1
    for j in range(len(a) - 1):
        k = next((i for i in range(j, len(a)) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            a[k], a[j] = a[j], a[k]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, len(a)):
            for h in range(j + 1, len(a)):
                num = pivot * a[i][h] - a[i][j] * a[j][h]
                a[i][h], rem = divmod(num, previous)
                assert rem == 0
        previous = pivot
    return sign * a[-1][-1]


def quartic_certificate():
    n, p = 32, 1009
    kept = [0, 1, 2, 4, 8, 16]
    labels = [pow(2, i, 101) for i in range(n)]
    labels[0] = 1 + sum(labels)
    assert len(set(labels)) == n and 31 not in kept
    # The actual dense dictionary is B[I | C | D], with B=I+J. We
    # calculate in the B-normalized coordinates, where the target is constant on kept.
    points = [[int(i == j) for i in kept] for j in kept]
    for power in (1, 2):
        seed = walsh([x**power for x in labels])
        assert all(value > 0 for value in seed)
        points.extend([[seed[i ^ t] for i in kept] for t in range(n)])
    monomials = list(combinations_with_replacement(range(5), 4))
    rows = []
    for point in points:
        coord = [a - point[-1] for a in point[:-1]]
        rows.append([prod(coord[i] for i in term) for term in monomials])
    assert len(rows) == len(monomials) == 70 and 38**4 < 2 * 32**4
    residue = modular_det(rows, p)
    assert residue and integer_det(rows) % p == residue
    print(f"n=32: 70 x 70 quartic determinant = {residue} mod {p}; exact integer determinant agrees.")


def subgroup_certificate(n, degree):
    p = 1_000_000_007
    m = n // 4
    orbits = 9
    terms = [[] for _ in range(m)]
    for term in combinations_with_replacement(range(1, m), degree):
        weight = 0
        for s in term:
            weight ^= s
        terms[weight].append(term)
    chosen = []
    for group in terms:
        found = {}
        for term in group:
            node = pow(2, sum(4**s for s in term), p)
            found.setdefault(node, term)
            if len(found) == orbits:
                break
        assert len(found) == orbits
        chosen.extend(found.values())
    # Lift inverse Walsh residues to small positive integer time-domain profiles.
    # Work from ordinary shifted columns in the final minor.
    seed_windows = []
    for orbit in range(1, orbits):
        values = [1] + [pow(2, orbit * 4**s, p) for s in range(1, m)]
        window = [(x * pow(m, -1, p)) % p or p for x in walsh(values)]
        seed_windows.append(window)
    seeds = [sum(seed_windows[:4], []), sum(seed_windows[4:], [])]
    points = [[int(i == j) for i in range(m)] for j in range(m)]
    for seed in seeds:
        points.extend([[seed[t ^ i] for i in range(m)] for t in range(n)])
    rows = []
    for point in points:
        coeffs = walsh(point)
        rows.append([prod(coeffs[s] for s in term) % p for term in chosen])
    assert len(rows) == len(chosen) == 2 * n + m
    residue = modular_det(rows, p)
    assert residue and (n + m)**degree < 2 * n**degree
    print(f"n={n}: degree {degree}, full {len(rows)} x {len(rows)} minor = {residue} mod {p}.")


def separated_control():
    n = 64
    factors = [[1] * 6, [2, 3, 5, 7, 11, 13], [17, 19, 23, 29, 31, 37]]
    phase = [[prod(row[i] for i in range(6) if s >> i & 1)
              for s in range(n)] for row in factors]
    assert len(set(phase[1])) == n
    common = [1 + sum(phase[-1])] + [1] * (n - 1)
    denoms = [common[s] * prod(factors[i//2][i] for i in range(6) if s >> i & 1)
              for s in range(n)]
    scale = lcm(*denoms)
    x = walsh([scale // q for q in denoms])
    assert x[0]
    counts = []
    for curve in phase:
        seed = walsh([a * b for a, b in zip(curve, common)])
        assert all(seed)
        reads = [sum(v * seed[i ^ t] for i, v in enumerate(x)) for t in range(n)]
        counts.append(sum(v != 0 for v in reads))
    assert sum(counts) < n
    print("n=64: 64 distinct projective profiles, product-mask live reads", counts, "of 192.")


def positive_control():
    n = 4
    seed = [2, -1, -1, -1]
    columns = [[seed[a ^ t] for a in range(n)] for t in range(n)] * 2 + [[1]*n]*n
    checked = 0
    for b in range(n):
        groups = [[(4*j+i, -1) for i in range(n) if i != b] for j in range(2)]
        groups.extend([[(4*j+b, 1), (8+j, 1)] for j in range(2)])
        occupied = [col for group in groups for col, _ in group]
        assert len(occupied) == len(set(occupied))
        for a in range(n):
            for c in range(n):
                for d in range(n):
                    result = sum(columns[col][a]*weight for col, weight in groups[c] if c == d)
                    assert result == 3 * int(a == b and c == d)
                    checked += 1
    print("n=4: dense three-block positive control verified on all", checked, "entries.")


def null_vector(rows):
    """Return one nonzero rational vector killed by a rectangular integer matrix."""
    a = [[Fraction(v) for v in row] for row in rows]
    pivots = []
    for j in range(len(a[0])):
        i = len(pivots)
        pivot = next((h for h in range(i, len(a)) if a[h][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        scale = a[i][j]
        a[i] = [x / scale for x in a[i]]
        for h, row in enumerate(a):
            if h != i and row[j]:
                a[h] = [x - row[j] * y for x, y in zip(row, a[i])]
        pivots.append(j)
    free = next(j for j in range(len(a[0])) if j not in pivots)
    out = [Fraction(0)] * len(a[0])
    out[free] = 1
    for i, j in enumerate(pivots):
        out[j] = -a[i][free]
    scale = lcm(*(x.denominator for x in out))
    return [int(x * scale) for x in out]


def two_component_control():
    # Six groups of four bits. Each mask is a sum of two products across the
    # groups, so on one group every conditional function lies in a 2-space.
    m, groups, blocks = 16, 6, 3
    def local(j, term, group):
        return [1 + pow(2 + u, 2 + 3*j + group + term, 101) for u in range(m)]
    windows = []
    for group in range(groups):
        j = group // 2
        basis = [local(j, c, group) for c in range(2)]
        rows = [[v * (-1)**((u & t).bit_count() % 2) for u, v in enumerate(b)]
                for b in basis for t in range(7)]
        windows.append(null_vector(rows))
    assert all(any(w) for w in windows)
    upper_bounds = []
    for j in range(blocks):
        live = 1
        for group, window in enumerate(windows):
            transformed = [walsh([x*y for x, y in zip(window, local(j, c, group))])
                           for c in range(2)]
            allowed = [t for t in range(m) if any(v[t] for v in transformed)]
            if group // 2 == j:
                assert all(t >= 7 for t in allowed)
            live *= len(allowed)
        upper_bounds.append(live)
    assert sum(upper_bounds) < m**groups
    print(f"n={m**groups}: two-component mask control, at most {sum(upper_bounds)} "
          "live reads across three blocks (exact factor-space calculation).")


if __name__ == "__main__":
    positive_control()
    quartic_certificate()
    subgroup_certificate(64, 3)
    subgroup_certificate(128, 2)
    separated_control()
    two_component_control()
