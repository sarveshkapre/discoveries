"""Exact cross-check for Thanh 1.20. Uses original coefficients and one-based terms."""
from itertools import count

if not __debug__:
    raise RuntimeError("Run with assertions enabled, without -O.")

C = (-15, 13, 2, 16, -12, -3)
assert sum(C) == 1


def greedy():
    terms = list(range(1, len(C)))
    chosen, forbidden = set(terms), set()
    while True:
        y = terms[-1]
        w = sum(c * a for c, a in zip(C[:-1], terms[-5:]))
        for x in count(y + 1):
            v = w - 3 * x
            if x in forbidden or x == v or v in chosen:
                continue
            forbidden.add(v)
            chosen.add(x)
            terms.append(x)
            yield x, v, terms, forbidden
            break


def check(stages=6):
    gen = greedy()
    for _ in range(213 - 5):
        x, _, terms, forbidden = next(gen)
    assert len(terms) == 213 and terms[-5:] == [446, 447, 448, 450, 500]
    assert max(forbidden) == 492
    print("prefix OK", len(terms), terms[-5:], max(forbidden))
    # Translate to zero-based coordinates for the block formula.
    X, G, n = 499, 50, 212

    def require(origin, offsets, marks):
        assert len(offsets) == len(marks)
        for dx, dv in zip(offsets, marks):
            x, v, _, _ = next(gen)
            assert (x-1, v-1) == (origin+dx, origin+dv), (len(terms), x, v)

    for i in range(stages):
        assert max(forbidden) <= X + 1 and X < 16*G-14
        assert [a-1-X for a in terms[-5:]] == [-G-4, -G-3, -G-2, -G, 0]
        require(X, (1, 3, 4, 5, 7, 10, 11, 13, 16),
                (-16*G+14, -2, 2*G-2, 15*G-13, 2, -2, -24, 8, 8))
        Z = X + 15*G-14
        for r in range(X+16, Z, 6):
            require(r, (1, 3, 6), (-4, -2, -2))
        require(Z, (2, 3, 4, 5, 6, 8, 9, 10, 12), (-7, -14, 20, 34, 18, 1, -10, 7, 7))
        require(Z, (12+5*G,), (X-2-Z,))
        n, X, G = n + 15*G//2 + 4, X+20*G-2, 5*G
        assert (len(terms)-1, terms[-1]-1, terms[-1]-terms[-2]) == (n, X, G)
        assert max(forbidden) <= X + 1
        print(f"stage {i+1} OK, a({n+1})={X+1}, preceding gap {G}")


if __name__ == "__main__":
    check()
