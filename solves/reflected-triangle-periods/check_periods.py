"""Check normalized A386381 directly and by the even-coefficient recurrence.

Run with Python 3.10+ and assertions enabled. No packages or downloads.
The integer triangle is exact for the initial comparison. At larger
indices it is reduced only modulo a power of two large enough for all
subsequent exact divisions and residue checks.
"""
from fractions import Fraction
from math import factorial


def triangle(limit, precision=None):
    mask = -1 if precision is None else (1 << (2 * limit + precision)) - 1
    row = [1]
    for n in range(1, 2 * limit + 3):
        new = [0, row[-1]]
        for k in range(2, n + 1):
            new.append((new[-1] + (n - 2) * row[n - k]) & mask)
        row = new
        if n % 2 == 0:
            assert row[-1] % (1 << (n - 2)) == 0
            yield row[-1] >> (n - 2)


def tangent(limit):
    t = [Fraction(0), Fraction(1)]
    for r in range(2, limit + 1):
        t.append(sum(t[i] * t[r-i] for i in range(1, r)) / (2 * r - 1))
    assert all(x.denominator % 2 for x in t)
    return t


def pair(m, r, t):
    """Coefficient and its ordinary polynomial derivative at m."""
    if r == 0:
        a = (2*m + 1)**2 + 1
        return Fraction((m+1)*a), Fraction(a + 4*(m+1)*(2*m+1))
    p, dp = 1, 0
    for j in range(r):
        y = m - j
        p, dp = p*y*(2*y+1), dp*y*(2*y+1) + p*(4*y+1)
    assert p % factorial(r) == 0
    y = m - r
    z = (4*y+3)*(2*y+1)**2*t[r+1] - t[r]
    dz = 4*(2*y+1)*(6*y+4)*t[r+1]
    return p*p*z/4, (2*p*dp*z + p*p*dz)/4


def mod(x, d):
    assert x.denominator % 2 == 1
    return x.numerator * pow(x.denominator, -1, d) % d


def check_coefficients(t):
    count = 0
    for m in range(32):
        for r in range(17):
            c, e = pair(m, r, t)
            bit = (r == 2 and m % 4 in (2, 3)) or (r == 3 and m % 4 == 3)
            assert mod(c, 2) == mod(e, 2) == bit
            if m < r:
                assert c == e == 0
            for k in range(3, 13):
                q = 1 << k
                f, g = pair(m+q, r, t)
                assert mod(f-c-q*e, q*q//4) == 0
                assert mod(f-c, q) == 0 and mod(g-e, q//2) == 0
                count += 1
    print("Coefficient and derivative shift checks:", count)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    t = tangent(66)
    exact = list(triangle(64))
    assert exact[:9] == [1, 2, 40, 4135, 1407545, 1206495850, 2194529038300,
                         7527127006270775, 44661502371608560825]
    assert exact[8] % 16 == 9 and exact[16] % 32 == 17
    for m in range(64):
        assert exact[m+1] == sum(pair(m, r, t)[0]*exact[m-r] for r in range(m+1))
    print("Exact recurrence agrees with the triangle through m = 64")
    check_coefficients(t)
    last = 2048
    b = list(triangle(last, 20))
    assert all((b[i]-v) % 2**20 == 0 for i, v in enumerate(exact))
    for k in range(1, 11):
        q, p = 1 << k, 1 << max(2, k)
        assert all((x-y) % q == 0 for x, y in zip(b[p:], b))
        assert any((x-y) % q for x, y in zip(b[p//2:], b))
        if k >= 3:
            diff = [(x-y)//q for x, y in zip(b[q:], b)]
            assert all(d % 2 == (i % 8 in (0, 7)) for i, d in enumerate(diff))
            for ell in range(1, k-1):
                h = 1 << (ell+2)
                assert all((x-y) % (1 << ell) == 0 for x, y in zip(diff[h:], diff))
            if k >= 4:
                assert all((x-y) % (1 << (k-4)) == 0 for x, y in zip(diff, previous))
            previous = diff
            for i, target in [(0, 1), (7, 7)]:
                assert sorted(x % q for x in b[i:q:8]) == list(range(target, q, 8))
        print(f"mod {q:4d}: shift {p:4d} passes, half-shift fails")
    print(f"All available slope and restricted residue checks through m = {last} passed")


if __name__ == "__main__":
    main()
