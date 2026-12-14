"""Small direct counts and large exact arithmetic for the nested cutoffs paper."""
from fractions import Fraction
from itertools import product

WIDTHS = (6265648, 1585689, 401300, 101560, 25702, 6505, 1646,
          417, 105, 27, 7, 1, 1)


def color(q, widths, x, y, z):
    for l in widths:
        t = q-l
        if y >= t:
            return x < t or z < t
        if x >= t or z >= t:
            return False
        if y < l:
            return x <= y or z < y
        if x < l or z < l:
            return True
        x, y, z = x-l, y-l, z-l
        q -= 2*l
    raise ValueError("Input outside the finite alphabet")


def count(widths):
    total, m = 0, 0
    for l in reversed(widths):
        q = 2*l + m
        numerator = (9*q**4 + m*q**3 - 3*m*m*q*q + 3*m**3*q - 10*m**4 - 8*l*m)
        contribution, remainder = divmod(numerator, 12)
        assert not remainder
        total += contribution
        m = q
    return m, total


def compositions(n):
    if n == 0:
        yield ()
    for i in range(1, n+1):
        for tail in compositions(n-i):
            yield (i, *tail)


def main():
    tested = 0
    for n in range(1, 8):
        for widths in compositions(n):
            q, value = count(widths)
            assert q == 2*n
            f = {w:color(q, widths, *w) for w in product(range(q), repeat=3)}
            literal = sum(f[w[:3]] != f[w[1:]] for w in product(range(q), repeat=4))
            assert literal == value, (widths, value, literal)
            tested += 1
    print(f"Direct checks passed for {tested} width lists.")
    q, value = count(WIDTHS)
    assert q == 2**24 and value == 60120261186351127714530146680
    rate = Fraction(value, q**4)
    assert rate > 1 - Fraction(94835, 393216)
    lo, hi = (Fraction(n, 10**20) for n in (25307658654159946227,25307658654159946228))
    polynomial = lambda r: 3*r**3+3*r**2+3*r-1
    assert polynomial(lo) < 0 < polynomial(hi)
    assert rate < (37-9*hi**2)/48 < (37-9*lo**2)/48 < rate + Fraction(36,10**17)
    print(f"24-bit cut rate = {rate}")
    print("The gap to the nested supremum lies strictly between 0 and 3.6e-16.")


if __name__ == "__main__":
    main()
