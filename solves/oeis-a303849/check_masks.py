"""Recompute both entries from the original digit rule, with no phase assumption."""
from hashlib import sha256
from math import isqrt

TABLE = "552cd2b749f9006f940988f9637673e466af13251a5380f5a1fea9cd343f79e5"


def prime(n):
    return n >= 2 and all(n % v for v in range(2, isqrt(n) + 1))


def greedy(accept, size):
    a = [1]
    used = {1}
    short, long = {}, {}
    while len(a) < size:
        s = str(a[-1])
        k = len(s)
        # For each possible shorter length, the uncovered prefix is constant.
        for m in range(1, k):
            if not accept(int(s[:-m])):
                continue
            x = short.get(m, 10 ** (m - 1))
            while x in used:
                x += 1
            short[m] = x
            if x < 10**m:
                break
        else:
            # Longer numbers are tested in increasing order. Each rejection
            # persists for every mask of this same length.
            x = long.get(k, 10**k)
            while x in used or not accept(int(str(x)[:-k])):
                x += 1
            long[k] = x
        assert x not in used and len(str(x)) != k
        used.add(x)
        a.append(x)
    return a


def visible(x, y):
    big, small = sorted((str(x), str(y)), key=len, reverse=True)
    return int(big[:-len(small)])


if __name__ == "__main__":
    a = greedy(prime, 10001)
    assert a == greedy(lambda x: x % 2 == 0, 10001)
    data = "".join(f"{i} {x}\n" for i, x in enumerate(a, 1)).encode()
    assert sha256(data).hexdigest() == TABLE
    for digit in range(1, 10):
        b = greedy(lambda x: x % (digit + 1) == digit, 10001)
        assert all(visible(x, y) == digit for x, y in zip(b, b[1:]))
        index = {x: i for i, x in enumerate(b)}
        assert all(index[x] <= 20*x for x in range(1, 501))
    print("Both OEIS tables matched. Checked 90,000 transitions across nine least digits.")
