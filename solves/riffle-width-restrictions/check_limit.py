"""Expand rational one-parameter riffle terms over F2(z), including their poles."""
from functools import cache
from itertools import product


def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return value


def divmod_poly(a, b):
    assert b
    q = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        q ^= 1 << shift
        a ^= b << shift
    return q, a


def reduced(a, b):
    assert b
    x, y = a, b
    while y:
        x, y = y, divmod_poly(x, y)[1]
    return divmod_poly(a, x)[0], divmod_poly(b, x)[0]


def add_rat(x, y):
    a, b = x
    c, d = y
    return reduced(mul(a, d) ^ mul(c, b), mul(b, d))


def times(x, y):
    return reduced(mul(x[0], y[0]), mul(x[1], y[1]))


def valuation(a):
    assert a
    return (a & -a).bit_length()-1


@cache
def lagrange(nodes, i, value):
    top, bottom = value
    result = (1, 1)
    for j, node in enumerate(nodes):
        if j != i:
            result = times(result, (top ^ mul(node, bottom), mul(bottom, nodes[i] ^ node)))
    return result


def check(n, k, shift=None):
    digits = tuple(range(n))
    nodes = tuple(range(k*(n-1)+1))
    if shift is None:
        shift = 1+max(sum(valuation(a^b) for b in digits if a != b) for a in digits)
    words = list(product(digits, repeat=k))
    poles = mistakes = 0
    for a, b in product(words, repeat=2):
        prefixes = [0]
        for j in range(k):
            prefixes.append(prefixes[-1] ^ (b[j] << (shift*j)))
        entry = (0, 1)
        for u, x in enumerate(nodes):
            term = lagrange(nodes, u, (prefixes[-1], 1))
            for i in range(k):
                arg = (x ^ prefixes[i], 1 << (shift*i))
                term = times(term, lagrange(digits, a[i], arg))
            poles += (term[1] & 1) == 0
            entry = add_rat(entry, term)
        numerator, denominator = entry
        mistakes += (denominator & 1) == 0 or (numerator & 1) != int(a == b)
    return len(words)**2, len(nodes), poles, mistakes


if __name__ == "__main__":
    for n, k in [(3, 2), (3, 3), (4, 2)]:
        entries, width, poles, mistakes = check(n, k)
        assert mistakes == 0 and poles > 0
        print(f"F2(z), n={n}, k={k}: {entries} entries, width {width}, "
              f"{poles} term occurrences with poles, every sum specializes correctly.")
    _, _, _, mistakes = check(3, 2, shift=1)
    assert mistakes
    print(f"Insufficient spacing at n=3, k=2: {mistakes} incorrect or nonregular entries.")
