"""Check the flipped rules by counting accepted triples and cut shifts together."""
from fractions import Fraction
from itertools import product

SEVEN = [(45, 48), (20, 15)]
TWENTY_FOUR = [
    (5786189, 6252645), (1297502, 1914243), (418036, 616741), (134685, 198705),
    (43393, 64020), (13981, 20626), (4504, 6646), (1451, 2141), (468, 690),
    (151, 222), (48, 72), (16, 23), (5, 7), (2, 2), (0, 1), (1, 0)
]


def color(q, pairs, x, y, z):
    parity = False
    for low, high in pairs:
        t = q - high
        if y >= t:
            return (min(x, z) < t) ^ parity
        if max(x, z) >= t:
            return parity
        if y < low:
            return (x <= y or z < y) ^ parity
        if min(x, z) < low:
            return not parity
        x, y, z = x-low, y-low, z-low
        q = t-low
        parity = not parity
    raise ValueError("No letter remains")


def through_counts(pairs):
    # Use ordinary cuts plus a separate count of ones, in place of Lean's weight k.
    m, ones, cuts = 0, 0, 0
    for low, high in reversed(pairs):
        t = low + m
        q = t + high
        ones = m**3 - ones
        strip3 = 3*t*q*(t*t-m*m)+(q-2*t)*(3*t*low**2-2*low*(low**2-1))
        assert strip3 % 3 == 0
        cuts += (2*t*high*(q*q+high*high) + strip3//3
                 + 2*low*(q-low)*m*m + 2*(high-low)*ones)
        extra3 = 2*(t**3-m**3)+low
        assert extra3 % 3 == 0
        ones += high*(q*q-high*high)+extra3//3
        m = q
    return m, ones, cuts


def tiny():
    tests = 0
    for q in range(1, 9):
        for low in range(q+1):
            for high in range(q-low+1):
                m = q-low-high
                for a in range(m+1):
                    ps = [(low, high), (a, m-a)]
                    f = {p:color(q, ps, *p) for p in product(range(q), repeat=3)}
                    cuts = sum(f[p[:3]] != f[p[1:]] for p in product(range(q), repeat=4))
                    assert through_counts(ps) == (q, sum(f.values()), cuts)
                    tests += 1
    print(tests, 'two-layer tests passed by direct quadruple enumeration.')


def check_seven():
    # Count both incident colors directly for every shared pair. This visits
    # all 128^3 input triples and accounts for each of the 128^4 quadruples.
    q = 128
    ones = cuts = 0
    for x, y in product(range(q), repeat=2):
        a = sum(color(q, SEVEN, x, y, z) for z in range(q))
        b = sum(color(q, SEVEN, w, x, y) for w in range(q))
        ones += a
        cuts += a*(q-b) + b*(q-a)
    assert (q, ones, cuts) == through_counts(SEVEN)
    rate = Fraction(cuts, q**4)
    assert rate == Fraction(6365545, 8388608) > Fraction(7588243785854181430, 10**19)
    print('7-bit rate', rate)


def check_large():
    q, ones, cuts = through_counts(TWENTY_FOUR)
    assert q == 2**24 and 0 < ones < q**3
    assert cuts == 60121626789114952960138160098
    rate = Fraction(cuts, q**4)
    assert rate > Fraction(758841614915536, 10**15)
    print('24-bit rate', rate)


if __name__ == '__main__':
    tiny()
    check_seven()
    check_large()
