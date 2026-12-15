"""Independent controls for the binary-form argument and the rational six reads.

Only Python's standard library is needed. Invoke with assertions enabled.
Coefficient j stands for X^j Y^(e-j) in a form of degree e.
"""
from fractions import Fraction as Q
from itertools import product


def nullspace(rows, p):
    columns = len(rows[0])
    rows = [list(row) for row in rows]
    pivots = []
    for j in range(columns):
        i = len(pivots)
        k = next((k for k in range(i, len(rows)) if rows[k][j] % p), None)
        if k is None:
            continue
        rows[k], rows[i] = rows[i], rows[k]
        t = pow(rows[i][j], -1, p)
        rows[i] = [a*t % p for a in rows[i]]
        for k in range(len(rows)):
            if i != k:
                a = rows[k][j]
                rows[k] = [(x-a*y) % p for x, y in zip(rows[k], rows[i])]
        pivots.append(j)
    basis = []
    for j in sorted(set(range(columns))-set(pivots)):
        v = [0]*columns
        v[j] = 1
        for i, h in enumerate(pivots):
            v[h] = -rows[i][j] % p
        basis.append(v)
    return basis


def check_forms(p, n):
    count = 0
    low = 0
    for j in range(n):
        for end in product(range(p), repeat=n-j-1):
            moments = (0,)*j+(1,)+end
            count += 1

            def hankel(d):
                return [moments[i:i+d+1] for i in range(n-d)]

            for s in range(1, n//2+1):
                short = nullspace(hankel(s), p)
                if not short:
                    continue
                # All forms in degree n-s in the kernel must be multiples
                # of the same minimal form. Compare two computed subspaces.
                assert len(short) == 1
                d = n-s
                long = nullspace(hankel(d), p)
                multiples = [[0]*i+short[0]+[0]*(d-s-i) for i in range(d-s+1)]
                assert len(long) == len(multiples)
                assert len(nullspace(multiples, p)) == d+1-len(long)
                assert len(nullspace(multiples+long, p)) == d+1-len(long)
                for v in multiples:
                    assert all(sum(a*b for a, b in zip(row, v)) % p == 0 for row in hankel(d))
                low += 1
                break
    assert count == (p**n-1)//(p-1)
    return count, low


def six():
    t = [0, Q(1, 4), Q(1, 3), Q(2, 5), Q(1, 2), 1]
    rows = [[26, 8, 2], [22, 10, 4], [28, 10, 4]]
    a, b, c = rows
    assert sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3)) == 72
    pairs = [[(0, 1), (2, 5), (3, 4)], [(0, 3), (1, 2), (4, 5)],
             [(0, 3), (1, 4), (2, 5)]]
    for target, match in zip(rows, pairs):
        assert sorted(sum((list(pair) for pair in match), [])) == list(range(6))
        lane = {}
        weight = {}
        for j, (u, v) in enumerate(match):
            # Recover the weights by solving for the two lowest moments.
            lane[u] = lane[v] = j
            weight[u] = Q(target[1]-target[0]*t[v])/(t[u]-t[v])
            weight[v] = target[0]-weight[u]
        for i, j, k in product(range(3), repeat=3):
            got = sum(weight[u]*t[u]**k for u in range(6) if i == lane[u] == j)
            assert got == (target[k] if i == j else 0)
    print("Three independent targets, 6 rational reads, all 81 coefficient equations.")


if __name__ == "__main__":
    six()
    for p, top in ((2, 10), (3, 8), (5, 7)):
        results = [check_forms(p, n) for n in range(2, top+1)]
        print(f"F_{p}, 2 <= n <= {top}, {sum(a for a, _ in results)} projective targets, "
              f"{sum(b for _, b in results)} kernel comparisons.")
