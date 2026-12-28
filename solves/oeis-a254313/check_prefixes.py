"""Independent decimal enumeration and rigorous integer enclosures. Python 3.9+."""

from math import isqrt


def literal(n):
    """Collect every positive prefix of every n-digit triangular number."""
    first = 10 ** (n - 1)
    seen = set()
    r = 1
    while True:
        v = r * (r + 1) // 2
        if v >= first * 10:
            break
        if v >= first:
            while v:
                seen.add(v)
                v //= 10
        r += 1
    k = 1
    while k in seen:
        k += 1
    return k


def formula(n):
    b = 10 ** (n // 2)
    if n % 2 == 0:
        return b // 2 + (isqrt(4 * b) + 1) // 2
    # Bound both radicals in units of 1/q. Use numerator and denominator
    # scaled by 2q throughout, including when the first radical is zero.
    q = 10 ** (n + 12)
    x = isqrt(8 * (b * b - 1) * q * q) - q
    y = 2 * q - isqrt(2 * q * q)
    f = x % (2 * q)
    assert f + 1 < 2 * q
    assert f // y == (f + 1) // (y - 1)
    return b + f // y


def has_prefix(n, k):
    width = 10 ** (n - len(str(k)))
    start = k * width
    # Largest index strictly below start, by the quadratic formula.
    i = (isqrt(8 * start - 7) - 1) // 2
    return (i + 1) * (i + 2) // 2 < start + width


if __name__ == "__main__":
    for n in range(1, 11):
        assert literal(n) == formula(n), n
    for n in range(1, 1001):
        k = formula(n)
        assert not has_prefix(n, k) and has_prefix(n, k - 1), n
    print("Lengths 1–10 passed literal enumeration. Lengths 1–1000 passed boundary checks.")
    print("First 27 values:", *(formula(n) for n in range(1, 28)))
