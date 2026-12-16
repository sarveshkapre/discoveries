"""Reproduce the first-clause counts using the pinned-hole classification."""
from collections import Counter
from math import comb, factorial, perm, prod
from fractions import Fraction

from check import clauses, classify, orbit, rup


def partitions(k, cap=None):
    if k == 0:
        yield ()
        return
    for b in range(min(k, cap or k), 0, -1):
        for rest in partitions(k - b, b):
            yield (b,) + rest


def count(m, n):
    """Counts including the input clauses, without using representatives."""
    assert m > n >= 3
    automatic = 0
    early = 0
    for k in range(n):
        q = n - k
        ways = comb(n, k)
        automatic += ways * factorial(q) * perm(m, q - 1) * (m - q + 1)**k
        if q >= 3:
            early += ways * m * (m - 1)**k
        for d in range(1, q - 2):
            early += ways * perm(q, d) * perm(m, d + 1) * (m - d - 1)**k // 2
    return n * comb(m, 2), automatic, early


def shapes(m, n):
    """Emit (type, partition, forced length, signed clause, orbit size)."""
    def seat(r, h):
        return n * r + h + 1

    yield "collision", (), 0, frozenset([-1, -n - 1]), n * comb(m, 2)
    for k in range(n):
        q = n - k
        for blocks in partitions(k):
            occupied = len(blocks)
            owners = [i for i, b in enumerate(blocks) for _ in range(b)]
            pins = {-seat(r, h) for h, r in enumerate(owners)}
            denom = (prod(map(factorial, blocks)) *
                     prod(map(factorial, Counter(blocks).values())))
            maps, rem = divmod(perm(m, occupied) * perm(n, k), denom)
            assert rem == 0
            for d in [q - 1, *range(q - 2)]:
                end = d != q - 1
                holes = list(range(k, n))
                moves = [{seat(occupied + i, h) for h in holes[i + 1:]}
                         for i in range(d)]
                if end:
                    moves.append({seat(occupied + d, h) for h in holes[d:]})
                size = maps * perm(m - occupied, d + int(end)) * perm(q, d)
                if end and d:
                    assert size % 2 == 0
                    size //= 2
                goal = frozenset(pins.union(*moves))
                yield "early" if end else "automatic", blocks, d, goal, size


def test(m, n, expand=False):
    base = clauses(m, n)
    bins = Counter()
    seen = set()
    widths = Counter()
    number = 0
    for family, blocks, d, clause, size in shapes(m, n):
        assert rup(base, clause)
        assert all(not rup(base, clause - {x}) for x in clause)
        if expand:
            variants = orbit(clause, m, n)
            assert len(variants) == size and seen.isdisjoint(variants)
            seen.update(variants)
        bins[family] += size
        widths[len(clause)] += size
        number += 1
        if (m, n) == (5, 4):
            print(f"  {family:<9} pins {str(blocks):<10} forced {d} "
                  f"width {len(clause)} size {size}")
    if expand and (m, n) in [(4, 3), (5, 4)]:
        assert classify(m, n) == seen
    assert (bins["collision"], bins["automatic"], bins["early"]) == count(m, n)
    assert max(widths) == n * (n - 1) // 2
    assert widths[max(widths)] == factorial(n) * perm(m,n-1) + perm(n,n-3)*perm(m,n-2)//(1 if n==3 else 2)
    assert number == 1 + sum(max(1, n - k - 1) * len(list(partitions(k)))
                             for k in range(n))
    print(f"PHP({m},{n}): {sum(bins.values()):,} clauses, {number} orbits, "
          f"max width {max(widths)}, " + ("orbits expanded" if expand else "representatives checked"))


def partial(limit):
    """Exact grouped partial sum of the normalized limiting constant."""
    result = Fraction()
    for t in range(2, limit + 1):
        denom = factorial(t)
        result += Fraction(t**(t-2), factorial(t-2) * denom)
        for u in range(3, t+1):
            result += Fraction(t**(t-u), 2 * factorial(u) * factorial(t-u) * denom)
    return result


def main():
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    for n in range(3, 9):
        for m in (n + 1, n + 2):
            test(m, n, expand=(m <= 6))
    for n in range(3, 31):
        a = Fraction(sum(count(n + 1, n)), factorial(n) * factorial(n + 1))
        correction = Fraction(n * comb(n + 1, 2), factorial(n) * factorial(n + 1))
        # Automatic terms with k = n-2 and k = n-1 reach t = n and t = n+1.
        correction += Fraction((n+1)**(n-1), factorial(n-1) * factorial(n+1))
        for k in range(n-2):
            correction += Fraction(n**k, 2 * factorial(n-k) * factorial(k) * factorial(n))
        assert a == partial(n) + correction
    print("Normalized identities verified for n = 3 through 30.")
    print(f"Partial sum through t = 30: {float(partial(30)):.14f}")


if __name__ == "__main__":
    main()
