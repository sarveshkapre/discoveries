"""Verify the flattened columns by finite matrix iteration, using right powers."""

from hashlib import sha256
from itertools import chain, islice
from math import isqrt

# SHA-256 of the comma-joined decimal terms in the S,T,U fields, no newline.
PREFIX = {
    105540: (89, "78b4bfa8646241474b372871ac5d01aae8fa151ca6e4428f1796df142a9a5df9"),
    105541: (37, "61111be82e65569b165bd05da1f8d05df717f7329beca1caa7bcd398c94afc4e"),
    105542: (67, "c2deaea10517bd09286c210a1860969c5803801e551a0b5ae40b27051f3aa159"),
    105543: (36, "60523ba3f95575d72310b82b971bfd2d3698303aa7ff7e86db89abe28bf9400d"),
    105544: (30, "4c8c38c7235589de18a17bdadf914b9aa4f8354982835d0271814e02fffd4773"),
    105545: (57, "01932f6a504592d84152a05260af804bfc83b6a26f76136937f4aea761855432"),
}


def multiply(a, b):
    return [[sum(row[t]*b[t][s] for t in range(s, i+1))
             for s in range(i+1)] for i, row in enumerate(a)]


def columns(a, rows):
    power = a
    for j in range(rows):
        column = list(islice(chain.from_iterable(power), rows-j))
        assert len(column) == rows-j
        yield column
        power = multiply(power, a)


def fixed_block(n):
    a = [[0]*i + [1] for i in range(n)]
    a[1][0] = 1
    for _ in range(n+1):
        cols = list(columns(a, n))
        b = [[cols[j][i-j] for j in range(i+1)] for i in range(n)]
        if b == a:
            return b
        a = b
    raise AssertionError("block did not stabilize")


def check(index, terms):
    count, expected = PREFIX[index]
    data = ",".join(map(str, islice(terms, count)))
    assert sha256(data.encode("ascii")).hexdigest() == expected, index


def main(rows=800):
    a = fixed_block(max(37, isqrt(2*rows)+1))
    b = multiply(a, a)
    c = multiply(b, a)
    check(105540, chain.from_iterable(a))
    check(105541, map(sum, a))
    check(105542, chain.from_iterable(b))
    check(105543, (row[0] for row in b))
    check(105544, map(sum, b))
    check(105545, chain.from_iterable(c))
    print("All six published prefixes match.")
    sums = [0]*rows
    for j, column in enumerate(columns(a, rows)):
        for offset, value in enumerate(column):
            sums[j+offset] += value
    assert sums[:len(a)] == list(map(sum, a))
    for n in [35, 50, 100, 200, 400, rows-2]:
        print(f"S({n+1})/S({n}) = {sums[n+1]/sums[n]:.9f}")


if __name__ == "__main__":
    main()
