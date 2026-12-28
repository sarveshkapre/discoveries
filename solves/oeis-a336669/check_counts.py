"""Exact circular-word counts by independent sets of residue classes."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import gcd


@lru_cache(None)
def graph_count(moduli):
    # Distinct digits give distinct vertices, even for identical moduli.
    vertices = [(d, m, r) for d, m in enumerate(moduli, 1) for r in range(m)]
    avoid = []
    cover_zero = 0
    for i, (_, m, r) in enumerate(vertices):
        if r == 0:
            cover_zero |= 1 << i
        # Includes vertex i itself. Residues intersect exactly by CRT.
        avoid.append(sum(1 << j for j, (_, modulus, s) in enumerate(vertices)
                         if (r - s) % gcd(m, modulus) == 0))

    @lru_cache(None)
    def independent(mask):
        if not mask:
            return 1
        i = (mask & -mask).bit_length() - 1
        return independent(mask ^ (1 << i)) + independent(mask & ~avoid[i])

    full = (1 << len(vertices)) - 1
    return independent(full) - independent(full & ~cover_zero)


def count(n, base=10):
    return graph_count(tuple(gcd(d, n) for d in range(1, base)))


def direct(n, base):
    return sum(w[0] != 0 and all(w[(i + d) % n] == d for i, d in enumerate(w))
               for w in product(range(base), repeat=n))


def main():
    for base in range(2, 11):
        for n in range(1, 6):
            assert count(n, base) == direct(n, base)
    table = [1] + [count(n) for n in range(1, 10001)]
    digest = sha256(",".join(map(str, table)).encode("ascii")).hexdigest()
    assert digest == "8e0dbc1de444d25f70d14a627cc7f044428b56c72fd0c3edf9cd08f922adb1ce"
    assert all(table[n] == table[gcd(n, 2520)] for n in range(1, len(table)))
    assert table[2520] == max(table) == 1717
    assert all((t == 1717) == (n % 2520 == 0) for n, t in enumerate(table) if n)
    print("45 direct counts and 10001 OEIS entries matched. Maximum 1717.")


if __name__ == "__main__":
    main()
