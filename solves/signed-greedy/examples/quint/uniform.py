"""Check the affine certificate for every integer r >= 0.

An inequality holds if its difference has nonnegative coefficients.
A congruence holds if the nonconstant coefficients vanish modulo the
modulus. These sufficient tests may fail on a different, valid table.
They use exact integers. Lean checks the proof independently.
"""
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")


class P(tuple):
    """Integer polynomial of degree at most three, constant term first."""

    def __new__(cls, *c):
        if len(c) == 1 and type(c[0]) is P:
            return c[0]
        assert 1 <= len(c) <= 4 and all(type(v) is int for v in c)
        return tuple.__new__(cls, c + (0,) * (4 - len(c)))

    def __add__(a, b):
        return P(*(x + y for x, y in zip(a, P(b))))

    __radd__ = __add__

    def __neg__(a):
        return P(*(-v for v in a))

    def __sub__(a, b):
        return a + (-P(b))

    def __rsub__(a, b):
        return P(b) + (-a)

    def __mul__(a, b):
        c = [0] * 7
        for i, x in enumerate(a):
            for j, y in enumerate(P(b)):
                c[i + j] += x * y
        assert not any(c[4:])
        return P(*c[:4])

    __rmul__ = __mul__

    def __floordiv__(a, k):
        assert all(x % k == 0 for x in a)
        return P(*(x // k for x in a))

    def __mod__(a, k):
        assert all(x % k == 0 for x in a[1:])
        return a[0] % k

    def __le__(a, b):
        return all(x <= y for x, y in zip(a, P(b)))

    def __lt__(a, b):
        return a + 1 <= b

    def __ge__(a, b):
        return P(b) <= a

    def __gt__(a, b):
        return P(b) < a


# Each pair (l, h) denotes l, l+12, ... up to h.
def miss(a, b):
    l, h = a
    L, H = b
    return l % 12 != L % 12 or h < L or H < l


def cover(a, intervals):
    x, h = a
    if h < x:
        return True
    for l, u in intervals:
        if l % 12 == x % 12 and l <= x <= u:
            x = u + 12
    return h < x


def shift(a, v):
    return a[0] + v, a[1] + v


def singleton(x):
    return P(x), P(x)


m = P(134442, 279936)
q = m // 6
M = P(10642732642, 44317483560, 46135692288)
A, B = 16 * m, 6 * m + 2
H0, H = P(1387203, 2888316), P(291290, 606528)
G0 = (M + 23 - 2 * m - H0) // 6
X0 = M + 2 + G0
E = P(-3010649401, -12541319424, -13060694016)
far_reset = P(3011254336, 12542579136, 13060694016)


def data(raw):
    assert len(raw) == 12
    l, h, g, b, j, d = [P(*raw[i:i+2]) for i in range(0, 12, 2)]
    return (l, h), g, b, j, d, (7 - m) * g + m * j


def endpoint(row):
    return shift(row[0], row[4])


def output(row):
    return shift(row[0], row[5] - 6 * row[4])


def verify(raw, reset):
    rows = list(map(data, raw))
    N, hole, extra = (B, H, 2 * m + 2) if reset else (A, H0, P(-1))
    points = list(map(singleton, range(4))) + list(map(endpoint, rows))
    marks = list(map(output, rows))
    for i, (c, g, b, j, d, v) in enumerate(rows):
        l, h = c
        assert P(3) <= l <= h and l % 12 == h % 12 and h + d <= N, ("span", i)
        assert all(p > 0 for p in [d, g, b, j]), ("gap", i)
    for i, t in enumerate(points):
        assert all(miss(t, p) for p in points[:i]), ("disjoint", i)
    for i, r in enumerate(rows):
        c, g, b, j, d, v = r
        # Each centre has a strictly earlier parent or is the last seed.
        parents = [singleton(3)] if g == b == j == P(1) else []
        parents += [endpoint(p) for p in rows if (p[4], p[1], p[2]) == (g, b, j)]
        assert cover(c, parents), ("parent", i)
        assert miss(endpoint(r), singleton(extra)), ("seed mark", i)
        assert all(miss(output(r), t) for t in points), ("collision", i)
        if reset:
            assert -G0 < output(r)[0] or output(r) == singleton(E), ("past", i)

        def blocked(x):
            if v - 6 * x == P(x):
                return True
            if v <= 6 * x and cover(shift(c, v - 6 * x), points):
                return True
            # If s+V-6D=y+x then s+D <= y iff V >= 7D+x.
            # This guards against using a mark before it is issued.
            past = [singleton(extra)]
            past += [output(p) for p in rows if 7 * p[4] + x <= p[5]]
            return cover(shift(c, x), past)

        if d <= 6:
            assert not any(d[1:])
            assert all(blocked(x) for x in range(1, d[0])), ("blocked", i)
        else:
            # At a long gap, trial 1 is separate. Later marks decrease
            # by 12 within each parity and are all at or behind the centre.
            assert d > 6 and c[0] == c[1] and v <= 12 and blocked(1), ("jump", i)
            for t in [2, 3]:
                last = d - 1 - (d - 1 - t) % 2
                assert cover((c[0] + v - 6 * last, c[0] + v - 6 * t), points), ("lane", i, t)
    assert all(miss(singleton(hole), p) for p in points), "hole"
    assert all(cover((hole + t, N), points) for t in [6, 12]), "column"
    assert any(r[0][1] + r[4] == N and
               (r[4], r[1], r[2]) == (P(2), P(1), P(2)) for r in rows)
    far = []
    for l, h in marks:
        if h <= N:
            continue
        assert h > N and (l == h or h - 12 <= N)
        far.append(h)
    target = far_reset if reset else M
    assert target in far and N + 2 in far and N + 5 in far, "pending"
    assert all(x <= target and ((not reset and x == M) or (x - N) % 3 == 2) for x in far)
    return 4 + sum(1 + (h - l) // 12 for l, h in points[4:])


def certify(tables):
    assert len(tables) == 2
    n0, n1 = (verify(t, i) for i, t in enumerate(tables))
    assert n0 == P(1235346, 2572296) and n1 == P(500417, 1041984)
    assert A < M and (M - A) % 3 == 1 and G0 > 3 and X0 <= 8 * G0
    assert A < X0 + E < M and (X0 + E - A) % 3 == 2
    loss = (3 * m + H - 26) // 6
    delta = H - 23 + 2 * m
    carry = m * G0 + 3 - m
    assert carry > far_reset and carry > B and carry % 6 == 3 and (carry - B) % 3 == 1
    assert m % 6 == 0 and delta % 6 == 3
    G1 = q * G0 - loss
    assert q > 8 and G1 > 8 * G0 + delta + 2 and G1 > -E
    assert (m - 15) * G0 > 2 * m - 6 and G1 * 6 + delta == carry
    index = n0 + 2 * ((M - 1 - A) // 3) + 2
    increment = n1 + 1 + 2 * ((delta - 1 - B) // 3)
    assert index == P(7094956394, 29544575352, 30757128192)
    assert increment == P(336082, 699840) and delta + 2 == P(560153, 1166400)
    print("Initial and restart counts", n0, n1)
    print("First gap", G0, "multiplier", q, "subtraction", loss)
    print("First right end", X0, "shift", delta + 2)
    print("Initial index", index, "index shift", increment)


if __name__ == "__main__":
    certify(json.loads(Path(__file__).with_name("affine.json").read_text()))
