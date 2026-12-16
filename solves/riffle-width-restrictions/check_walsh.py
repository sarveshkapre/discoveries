"""Exact controls for the translation-dictionary obstructions. Python 3 only."""
from itertools import combinations
from math import comb, lcm
from random import Random


def walsh(values):
    transformed = list(values)
    step = 1
    while step < len(values):
        for block in range(0, len(values), 2 * step):
            for left in range(block, block + step):
                right = left + step
                a, b = transformed[left], transformed[right]
                transformed[left], transformed[right] = a + b, a - b
        step *= 2
    return transformed


def translate_products(x, seed):
    """Use the original first forms; the checks do not assume Fourier inversion."""
    return [sum(a * seed[i ^ shift] for i, a in enumerate(x))
            for shift in range(len(x))]


def quadratic_control():
    n = 64
    monomials = [[], [(0, 1), (2, 3), (4, 5)], [(0, 5), (1, 2), (3, 4)]]
    def phase(terms, x):
        parity = sum((x >> a & 1) * (x >> b & 1) for a, b in terms) % 2
        return (-1) ** parity
    phases = [[phase(terms, x) for x in range(n)] for terms in monomials]
    space = [0]
    for _ in range(2):
        direction = next(h for h in range(1, n) if h not in space
                         and all(p[h ^ u] == p[h] * p[u] for p in phases for u in space))
        space += [u ^ direction for u in space]
    common = [1000] + [1 + i % 7 for i in range(1, n)]
    scale = lcm(*(common[i] for i in space))
    x = walsh([scale // v if i in space else 0 for i, v in enumerate(common)])
    assert x[0] != 0
    counts = []
    for p in phases:
        seed = walsh([a * b for a, b in zip(common, p)])
        assert all(seed)
        counts.append(sum(value != 0 for value in translate_products(x, seed)))
    assert counts == [16, 16, 16]
    print("Q, n=64: live translates", counts, "of 192; required 64.")


def modular_control():
    n = 1024
    rng = Random(20261126)
    # All four possible projective colors modulo 3 occur, with a varying scalar.
    colors = [(1, 0), (0, 1), (1, 1), (1, 2)]
    spectra = [[], []]
    classes = {c: [] for c in colors}
    for i in range(n):
        c = rng.choice(colors)
        classes[c].append(i)
        scale = rng.choice([1, 2])
        for j in range(2):
            spectra[j].append(scale * c[j] + 3 * rng.randrange(1, n))
    # Make both time-domain seeds fully dense without changing their reductions.
    for spectrum in spectra:
        spectrum[0] += 3 * sum(spectrum)
    assert all(classes.values())
    points = set(classes[(1, 1)])
    # Two disjoint pairs with the same difference form an affine plane.
    plane = None
    for h in range(1, n):
        lows = [u for u in sorted(points) if u < (u ^ h) and (u ^ h) in points]
        if len(lows) >= 2:
            u, v = lows[:2]
            plane = {u, u ^ h, v, v ^ h}
            break
    assert plane is not None and len(plane) == 4
    y = [pow(spectra[0][i], -1, 3) if i in plane else 0 for i in range(n)]
    x = [a % 3 for a in walsh(y)]
    assert any(x)
    counts = []
    for spectrum in spectra:
        seed = walsh(spectrum)
        assert all(seed)
        counts.append(sum(a % 3 != 0 for a in translate_products(x, seed)))
    assert counts == [256, 256]
    print("F_3, n=1024: live translates", counts, "of 2048; required 1024.")


def det(rows):
    """Fraction-free elimination, including the sign of row interchanges."""
    a = [list(row) for row in rows]
    sign, previous = 1, 1
    for i in range(len(a) - 1):
        if a[i][i] == 0:
            j = next((j for j in range(i + 1, len(a)) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                num = a[j][k] * pivot - a[j][i] * a[i][k]
                assert num % previous == 0
                a[j][k] = num // previous
        previous = pivot
    return sign * a[-1][-1]


def distance_control():
    n = 8
    rng = Random(8675309)
    seed = rng.sample(range(1, 100000), n)
    # [B | B*C] consists of two full translation orbits. B = I + all-ones.
    columns = [[1 + int(i == j) for i in range(n)] for j in range(n)]
    columns += [[sum(seed) + seed[i ^ j] for i in range(n)] for j in range(n)]
    count = 0
    for sub in combinations(columns, n):
        assert det(sub) != 0
        count += 1
    assert count == comb(16, 8)
    target = [1] + [0] * (n - 1)
    erased = columns[:6]
    for col in columns[6:]:
        assert det([*erased, target, col]) != 0
    print("Q, n=8: all", count, "maximal minors nonzero; distance 9.")
    print("All 10 projected directions pass the independence test; width 16 cannot decode.")


def graph_control():
    tested = 0
    for n in range(1, 7):
        edges = [((1 << u) | (1 << v)) for u, v in combinations(range(n), 2)]
        contained = [sum(1 << i for i, edge in enumerate(edges) if (s & edge) == edge)
                     for s in range(1 << n)]
        largest_first = sorted(range(1 << n), key=int.bit_count, reverse=True)
        for graph in range(1 << len(edges)):
            alpha = next(s.bit_count() for s in largest_first if not (graph & contained[s]))
            assert 3 * n <= graph.bit_count() + 6 * alpha
            tested += 1
    print("Independence inequality checked on", tested, "labeled graphs up to six vertices.")


def permutation_control():
    entries = 0
    for n in range(3, 13):
        copies, direct = (n + 1) // 2, n // 2
        forms = [[(n - 1) * int(a == i) - 1 for a in range(n)]
                 for repeat in range(copies) for i in range(n)] + [[1] * n for _ in range(direct)]
        assert all(all(row) for row in forms)
        for b in range(n):
            groups = [[(j*n + i, -1) for i in range(n) if i != b] for j in range(copies)]
            groups += [[(j*n + b, 1), (copies*n + j, 1)] for j in range(direct)]
            used = [pos for group in groups for pos, _ in group]
            assert len(groups) == n and len(used) == len(set(used))
            for group in groups:
                recovered = [sum(weight * forms[pos][a] for pos, weight in group) for a in range(n)]
                assert recovered == [(n - 1) * int(a == b) for a in range(n)]
                entries += n
    print("Dense permutation construction: verified", entries, "diagonal-lane coefficients.")


if __name__ == "__main__":
    quadratic_control()
    modular_control()
    distance_control()
    graph_control()
    permutation_control()
