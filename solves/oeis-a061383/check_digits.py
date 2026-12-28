"""Independent checks of membership, the moment tilt and finite length counts."""
from fractions import Fraction as F
from hashlib import sha256
from math import log, pi, sqrt


def good(n):
    digits = str(n)
    return sum(map(int, digits)) % len(digits) == 0


def polynomial(t):
    return sum(t**j for j in range(10))


def balance(t):
    return sum((j - 4) * t**j for j in range(10))


def check():
    terms = [n for n in range(46984) if good(n)]
    assert len(terms) == 10001
    assert sha256(",".join(map(str, terms)).encode("ascii")).hexdigest() == (
        "d1659d317418a4901c667093a83fd302e0eb844d945f3fcba016711c98659802"
    )
    x = F(16, 17)
    assert polynomial(x) / x**4 == polynomial(1/x) * x**5 < F(985, 100)
    left, right = F(0), F(1)
    for _ in range(60):
        mid = (left + right) / 2
        if balance(mid) < 0:
            left = mid
        else:
            right = mid
    assert balance(left) < 0 < balance(right)
    # Bound each occurrence of t separately to enclose the exponential rate.
    assert F("9.8491625176330") < polynomial(left) / right**4
    assert polynomial(right) / left**4 < F("9.8491625176331")
    t = float(mid)
    p = polynomial(t)
    rho = p / t**4
    var = sum((j - 4)**2 * t**j for j in range(10)) / p
    scale = (2 - (1 + t**9)/p) / sqrt(2*pi*var)
    print("Matched 10001 terms. Estimated rho, gamma", rho, log(10) / log(rho))

    # Coefficients for all suffixes, allowing zeros at their left ends.
    suffix = [1]
    for k in range(1, 161):
        by_lead = [sum(cnt for j, cnt in enumerate(suffix) if (d+j) % k == 0)
                   for d in range(1, 10)]
        exact = sum(by_lead)
        assert exact * 100**k <= 2 * 985**k
        assert by_lead[0] == by_lead[7]
        if k <= 4:
            assert exact == sum(10**(k-1) <= n < 10**k for n in terms)
        if k in (10, 40, 80, 160):
            print(k, "digits, actual/predicted", exact * sqrt(k) / (scale * rho**k))
        new = [0] * (len(suffix) + 9)
        for j, cnt in enumerate(suffix):
            for d in range(10):
                new[j+d] += cnt
        suffix = new


if __name__ == "__main__":
    check()
