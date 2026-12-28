"""Compare literal binary rows with ordinary Stirling numbers and matching counts."""

from collections import Counter
from hashlib import sha256
from itertools import chain, islice
from math import factorial


def child(parent, odd):
    # One-based column labels, but lists start at zero.
    new = [1]
    for k in range(2, len(parent) + 1 + odd):
        value = k*(parent[k-1] if k <= len(parent) else 0) + parent[k-2]
        if not odd:
            q, r = divmod(new[-1] + parent[k-2], k-1)
            assert r == 0
            value -= q
        assert value > 0
        new.append(value)
    return new


def matching_counts(m):
    # j disjoint pairs leave m-2j singletons and give m-j blocks.
    for j in range(m//2 + 1):
        ways = factorial(m) // (2**j * factorial(j) * factorial(m-2*j))
        yield m-j, ways


def digest(values, length):
    return sha256(",".join(map(str, islice(values, length))).encode("ascii")).hexdigest()


def check(depth=16):
    a = [0, 1, 2]
    for n in range(3, max(27, depth+3)):
        a.append(a[-1] + n*a[-2])
    assert digest(a[1:], 26) == "06490be99f6ed253c723f52c7267b0a612f2926c5666207a16cbaf25ab4e8f5b"
    rows = [[1, 1]]
    assert child(rows[0], False) == rows[0]
    stir = [1]
    total = 0
    columns = Counter()
    for i in range(2**depth):
        if i:
            rows.append(child(rows[i//2], bool(i%2)))
        row = rows[i]
        assert len(row) == i.bit_count() + 2
        total += sum(row)
        # Recover the auxiliary coefficients from T, without the bit recursion.
        c = 0
        for k, t in enumerate(row, 1):
            c, remainder = divmod(t-c, k)
            assert c >= 0 and remainder == 0
            columns[k] += c
        assert c == 0
        if (i+1) & i:
            continue
        n = (i+1).bit_length()-1
        stir = [0] + [k*stir[k] + stir[k-1] for k in range(1, len(stir))] + [1]
        counts = Counter()
        for k, coeff in enumerate(stir):
            for blocks, num in matching_counts(k):
                counts[blocks] += coeff*num
        assert columns == counts
        assert total == sum(stir[k]*a[k+1] for k in range(1, n+2))
        assert total == sum((j+1)*v for j, v in counts.items())
        print(n, total)
    assert digest(chain.from_iterable(rows), 76) == (
        "d0a99d49143e026e49e97978cb0c3c8a65f2b9c2562e6c2a3e37dd12a877035c"
    )


if __name__ == "__main__":
    check()
