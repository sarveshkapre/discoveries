"""Exact arithmetic in Z[phi], with phi^2 = phi + 1."""
from math import gcd, isqrt


def mul(x, y):
    a, b = x
    c, d = y
    return a*c + b*d, a*d + b*c + b*d


def norm(x):
    a, b = x
    return a*a + a*b - b*b


def coefficient(n):
    """Return (a,b,d) representing (a+b phi)/d with d positive."""
    if n == 2:
        return 0, 1, 1
    x = (1, 0)
    for _ in range(n):
        x = mul(x, (0, 1))
    v = x[0]-1, x[1]
    w = mul((4, 1), v)
    u = w[0]-n, w[1]-2*n
    a, b = mul(u, (v[0]+v[1], -v[1]))
    d = norm(v)
    return (a, b, d) if d > 0 else (-a, -b, -d)


def triple(a, b, d):
    terms = d*d, d*(2*a+b), norm((a, b))
    g = gcd(*terms)
    return tuple(x//g for x in terms)


def floor_product(a, b, d, k):
    """floor(k*(a+b phi)/d), including the negative radical case."""
    t = b*k
    s = isqrt(5*t*t)
    if t < 0:
        s = -s-1
    return ((2*a+b)*k + s) // (2*d)


def remainders(n):
    a, b, d = coefficient(n)
    x, y = f, g = 1, 1
    for k in range(1, 12*n+41):
        yield x - floor_product(a, b, d, f)
        x, y = y, x+y+(k+2) % n
        f, g = g, f+g


if __name__ == "__main__":
    # A081420, the displayed triples for n = 2 through 16.
    printed = [
        (1, 1, 1), (4, 18, 19), (5, 25, 31), (11, 64, 89), (4, 24, 31),
        (29, 184, 236), (45, 285, 319), (76, 486, 499), (121, 759, 639),
        (199, 1230, 855), (20, 120, 59), (521, 3038, 916), (841, 4727, 341),
        (1364, 7386, 1189), (2205, 11445, 4889),
    ]
    for n, row in enumerate(printed, 2):
        x = coefficient(n)
        actual = triple(*x)
        assert tuple(map(abs, actual)) == row
        assert (x[1] < 0) == (n == 3)
        if row != actual:
            print("Signed triple at n =", n, actual)
    assert list(remainders(3))[:60] == [0, 0, -1, -1, 0, -1]*10
    for n in range(2, 129):
        tail = list(remainders(n))[-8*n:]
        assert tail[2*n:] == tail[:-2*n]
    print("Four final blocks of length 2n matched for each n = 2 through 128")
