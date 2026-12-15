"""Exact controls for the shared-decoder obstruction. Standard library only."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod


def multiply128(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a & 128:
            a ^= 0b10000011  # X^7 + X + 1
    return result


def eliminate(matrix, prime):
    """Return determinant of a square matrix and its reduced augmentation."""
    a = [[x % prime for x in row] for row in matrix]
    det = 1
    for col in range(len(a)):
        pivot = next((i for i in range(col, len(a)) if a[i][col]), None)
        if pivot is None:
            return 0, a
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            det = -det
        value = a[col][col]
        det = det * value % prime
        a[col] = [x * pow(value, -1, prime) % prime for x in a[col]]
        for i, row in enumerate(a):
            if i != col and row[col]:
                a[i] = [(x - row[col]*y) % prime for x, y in zip(row, a[col])]
    return det % prime, a


def multiplier_certificate(columns, inverse_first, kept, weights, prime):
    """Check a unit shared by two quartic evaluation spaces on a five-input restriction."""
    n = len(inverse_first)
    target = [inverse_first[i][31] for i in kept]
    assert target[0] and len(set(target)) == 1
    terms = list(combinations_with_replacement(range(4), 4))
    evaluations, pairs = [], []
    for j in [*kept, *range(n, 3*n)]:
        col = [x % prime for x in columns[j]]
        v = [sum(x*y for x, y in zip(inverse_first[i], col)) % prime for i in kept]
        diff = [x-v[-1] for x in v[:-1]]
        a = sum(w*x for w, x in zip(weights, diff)) % prime
        if a == 0:
            return None
        row = [prod(diff[i] for i in term) % prime for term in terms]
        evaluations.append(row)
        pairs.append([v[-1]*x for x in row] + [-a*x for x in row])
    # Fix one coefficient and use Cramer's rule to lift the solution to Q.
    for free in range(len(pairs[0])-1, -1, -1):
        system = [row[:free]+row[free+1:]+[-row[free]] for row in pairs]
        det, reduced = eliminate(system, prime)
        if not det:
            continue
        vector = [row[-1] for row in reduced]
        vector.insert(free, 1)
        assert all(sum(x*y for x, y in zip(row, vector)) % prime == 0 for row in pairs)
        numerator = vector[:len(terms)]
        multipliers = [sum(x*y for x, y in zip(row, numerator)) % prime for row in evaluations]
        if all(multipliers):
            assert 37**4 < 2*32**4
            return free, det, prod(multipliers) % prime
        return None
    return None


def impossible_symmetric_triple():
    n, prime, base = 32, 1009, 2**550
    # All nonzero residue classes are units. This also verifies irreducibility.
    inverse = {x: next(y for y in range(1, 128) if multiply128(x, y) == 1)
               for x in range(1, 128)}
    labels = [pow(2, i, 101) for i in range(n)]
    labels[0] = 1 + sum(labels)
    old = [[1 + int(i == 0) for i in range(n)]]
    for degree in (1, 2):
        normalized = [sum(v**degree * (-1)**((s & t).bit_count() % 2)
                          for s, v in enumerate(labels)) for t in range(n)]
        old.append([v + sum(normalized) for v in normalized])
    seeds, polys = [], []
    for j, block in enumerate(old, 1):
        seed, coefficients = [], []
        for g, entry in enumerate(block):
            const = entry % prime
            pattern = inverse[j*n + g] ^ (const % 2)
            poly = [prime*((pattern >> i) & 1) for i in range(7)]
            poly[0] += const
            coefficients.append(poly)
            seed.append(sum(x * base**i for i, x in enumerate(poly)))
        seeds.append(seed)
        polys.append(coefficients)
    assert min(min(seed) for seed in seeds) > 0
    height = factorial(n)*max(sum(q) for block in polys for q in block)**n
    assert base > height + 1
    columns = [[seed[i ^ t] for i in range(n)] for seed in seeds for t in range(n)]
    for y, col in enumerate(columns, n):
        for x in range(n):
            coeff = polys[y//n - 1][x ^ (y % n)]
            image = sum((c % 2) << i for i, c in enumerate(coeff))
            assert multiply128(image, x ^ y) == 1
            assert col[x] == sum(c * base**i for i, c in enumerate(coeff))
    # Normalize the ACTUAL specialized columns modulo 1009, including the
    # target. The first block is invertible here, hence also over Q.
    square = [list(row) for row in zip(*columns[:n])]
    identity = [[int(i == j) for j in range(n)] for i in range(n)]
    determinant, augmented = eliminate([row+unit for row, unit in zip(square, identity)], prime)
    assert determinant == 33
    inverse_first = [row[n:] for row in augmented]
    kept = (0, 1, 2, 4, 8, 16)
    target = [inverse_first[i][31] for i in kept]
    assert len(set(target)) == 1 and target[0] != 0
    monomials = list(combinations_with_replacement(range(5), 4))
    rows = []
    for j in [*kept, *range(n, 3*n)]:
        col = [a % prime for a in columns[j]]
        normalized = [sum(x*y for x, y in zip(inverse_first[i], col)) % prime for i in kept]
        # Over Q use z_last*v_i - z_i*v_last. Our unscaled modular differences
        # differ by the same nonzero scalar in this normalized chart.
        diff = [x - normalized[-1] for x in normalized[:-1]]
        rows.append([prod(diff[i] for i in term) for term in monomials])
    assert len(rows) == len(monomials) == 70 and 38**4 < 2*32**4
    residue, _ = eliminate(rows, prime)
    assert residue == 252
    digest = sha256(("\n".join(str(x) for seed in seeds for x in seed)+"\n").encode()).hexdigest()
    print(f"32 symbols, 96 integer reads. All {n*len(columns)} polynomial entries match the Cauchy certificate.")
    print(f"Every one of {comb(96,32)} maximal minors survives the height bound ({height.bit_length()} bits).")
    print(f"First-block determinant {determinant}, normalized quartic determinant {residue} modulo {prime}.")
    print(f"SHA-256 of 96 decimal integers, one per line: {digest}")
    certificate = multiplier_certificate(columns, inverse_first, (0,1,2,4,8), (1,2,4,8), prime)
    assert certificate == (68, 551, 870)
    print(f"Five-input obstruction on 69 reads. Free column, determinant and unit product modulo {prime}: {certificate}.")


def small_projection_controls():
    # RREF parameterizes each two-dimensional subspace of F_7^3 once.
    vectors = []
    for i, j in combinations(range(3), 2):
        slots = [(row, col) for row, pivot in enumerate((i, j))
                 for col in range(pivot+1, 3) if col != j]
        for entries in product(range(7), repeat=len(slots)):
            basis = [[0]*3 for _ in range(2)]
            basis[0][i] = basis[1][j] = 1
            for (row, col), val in zip(slots, entries):
                basis[row][col] = val
            vectors.append(basis)
    assert len(vectors) == 57
    tests = 0
    for basis in vectors:
        def evaluate(t):
            return [sum(c*t**j for j, c in enumerate(row)) % 7 for row in basis]
        cols = [evaluate(t) for t in range(1, 6)]
        for target in [*(evaluate(t) for t in range(7)), [row[-1] for row in basis]]:
            unused = list(range(5))
            for _ in range(2):
                for i, j in combinations(unused, 2):
                    mat = [[cols[i][d], cols[j][d], target[d]] for d in range(2)]
                    det, sol = eliminate(mat, 7)
                    if det:
                        break
                else:
                    raise AssertionError("No second spanning pair")
                for d in range(2):
                    assert (sol[0][-1]*cols[i][d] + sol[1][-1]*cols[j][d]) % 7 == target[d]
                unused.remove(i)
                unused.remove(j)
            tests += 1
    print(f"All 57 planes over F_7: disjoint-basis decoders verified for {tests} plane/target choices.")


def incompatible_pair():
    def p(t):
        return prod(t-i for i in range(1, 30))
    nodes = list(range(1, 95))
    remaining = [t for t in nodes if p(t)]
    assert len(remaining) == 65 and len(remaining) < 3*32
    for degree in (1, 2):
        for j in range(32):
            u, v = remaining[2*j:2*j+2]
            a = Fraction(p(0)*v**degree, p(u)*(v**degree-u**degree))
            b = Fraction(-p(0)*u**degree, p(v)*(v**degree-u**degree))
            assert a*p(u)+b*p(v) == p(0)
            assert a*p(u)*u**degree+b*p(v)*v**degree == 0
    print("94 samples: each pencil has 32 exact diagonal recoveries. Their span has only 65 of the 96 reads it needs.")


def multiplier_positive_control():
    # A nonzero quartic multiplier can exist in a perfectly decodable example.
    # It must be nonzero at every read for the common-multiplier test as stated.
    cols = []
    target = (0, 0, 0, 0, 1)
    for j in range(32):
        left = (1, j, j*j, 0, 0)
        right = (1, j, j*j, 0, 1)
        assert tuple(b-a for a, b in zip(left, right)) == target
        cols.extend([left, right])
    cols.extend((1, j, j*j, 1, 0) for j in range(5))
    multiplier = [v[3]**4 for v in cols]
    assert len(cols) == 69 and multiplier.count(0) == 64
    assert all(m*v[4] == 0 for v, m in zip(cols, multiplier))
    assert all(cols[j][:4] == cols[j+1][:4] and cols[j][4] != cols[j+1][4]
               for j in range(0, 64, 2))
    print("Positive control: a 69-read decoder with 32 disjoint recoveries has a nonzero quartic multiplier, but no unit multiplier.")


if __name__ == "__main__":
    impossible_symmetric_triple()
    small_projection_controls()
    incompatible_pair()
    multiplier_positive_control()
