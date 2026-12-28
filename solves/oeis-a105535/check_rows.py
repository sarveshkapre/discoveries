"""Verify the flattened diagonals by finite matrix iteration, using right powers."""

from hashlib import sha256
from itertools import chain, islice
from math import isqrt

# SHA-256 of the comma-joined decimal terms in the S,T,U fields, no newline.
PREFIX = {
    105535: (90, "2d26b138269e3952937c2f47eb3e299acbfdc009d0363fabf51af399f2ef3864"),
    105536: (35, "473dc8cb0ef01829cce59295e3ea611e72aac20428744a82bf8c8eb1d0d14f4b"),
    105537: (69, "0c26aee38684dfa8140efd4c48bd2f93d101dd2ed72772d395486fada77f5600"),
    105538: (29, "c5dffc5a8dbe74ef3d4f528935f9b170f4477845c7bdf21a696c92fd746ce03e"),
    105539: (59, "ceddf64a62e4a562ef3e2b7b9898f7a6c1aac602df0ebc0df382fdfa9a866a6c"),
}


def multiply(a, b):
    return [[sum(row[t]*b[t][s] for t in range(s, i+1))
             for s in range(i+1)] for i, row in enumerate(a)]


def diagonals(a, rows):
    power = a
    for offset in range(rows):
        diagonal = list(islice(chain.from_iterable(power), rows-offset))
        assert len(diagonal) == rows-offset
        yield diagonal
        power = multiply(power, a)


def fixed_block(n):
    a = [[0]*i + [1] for i in range(n)]
    for _ in range(n+1):
        diag = list(diagonals(a, n))
        b = [[diag[i-j][j] for j in range(i+1)] for i in range(n)]
        if b == a:
            return b
        a = b
    raise AssertionError("block did not stabilize")


def check(index, terms):
    count, expected = PREFIX[index]
    data = ",".join(map(str, islice(terms, count)))
    assert sha256(data.encode("ascii")).hexdigest() == expected, index


def main(rows=600):
    a = fixed_block(max(35, isqrt(2*rows)+1))
    b = multiply(a, a)
    c = multiply(b, a)
    check(105535, chain.from_iterable(a))
    check(105536, map(sum, a))
    check(105537, chain.from_iterable(b))
    check(105538, map(sum, b))
    check(105539, chain.from_iterable(c))
    print("All five published prefixes match.")
    sums = [0]*rows
    for offset, diagonal in enumerate(diagonals(a, rows)):
        for j, value in enumerate(diagonal):
            sums[offset+j] += value
    assert sums[:len(a)] == list(map(sum, a))
    for n in [33, 50, 100, 200, 400, rows-2]:
        print(f"S({n+1})/S({n}) = {sums[n+1]/sums[n]:.9f}")


if __name__ == "__main__":
    main()
