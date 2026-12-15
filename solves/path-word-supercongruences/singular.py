"""Exact cut sums for all masks in bounded widths, plus sharp positive examples."""
from functools import cache
from itertools import groupby, product
from math import comb
from random import Random


def groups(bits):
    """Chains of singular runs separated by single ordinary vertices."""
    i = 0
    chain = []
    for digit, items in groupby(bits):
        size = sum(1 for _ in items)
        if digit and size % 3 == 2:
            chain.append((i, size))
        elif digit or size >= 2:
            if chain:
                yield chain
            chain = []
        i += size
    if chain:
        yield chain


def exponent(bits, p):
    return sum(len(c) - len(c)//p for c in groups(bits))


@cache
def weight(n, a, b):
    return comb(n, a)*comb(n-a, b) if a+b <= n else 0


def cut_sum(tops, p=None, cuts=None):
    """With no cuts, compute the complete coefficient over all cuts."""
    previous = {0: 1}
    for t, n in enumerate(tops):
        if t == len(tops)-1:
            right = [0]
        elif cuts is None:
            right = range(1+min(n, tops[t+1]))
        else:
            right = range(p*cuts[t], p*(cuts[t]+1))
        previous = {b: sum(w*weight(n, a, b) for a, w in previous.items() if w)
                    for b in right}
    return previous[0]


def witness(bits, p):
    """Use high ordinary vertices to isolate groups of p and single runs."""
    top = [0 if bit else p**(1+i%2) for i, bit in enumerate(bits)]
    for chain in groups(bits):
        used = len(chain) - len(chain) % p
        for i, (start, size) in enumerate(chain):
            if i < used:
                if (i+1) % p:
                    top[start+size] = 1
            elif cut_sum([p-1]*size) % (p*p) == 0:
                top[start] = 1
    return tuple(p*n+(p-1)*t for n, t in zip(top, bits))


def sharp(bits, p):
    tops = witness(bits, p)
    d = exponent(bits, p)
    modulus = p**(d+1)
    value = cut_sum(tops)
    one = cut_sum(tops, p, (0,)*(len(bits)-1))
    assert min(tops) > 0
    assert value % p**d == 0 and value % modulus, (p, bits, d, value)
    assert one % modulus == value % modulus, (p, bits, tops, d, one, value)
    return value % modulus


def main():
    totals = []
    for p, width in ((2, 10), (3, 9), (5, 8), (7, 7)):
        checks = 0
        for n in range(1, width+1):
            for bits in product((0, 1), repeat=n):
                sharp(bits, p)
                checks += 1
        print('prime', p, 'widths 1 to', width, 'sharp witnesses', checks)
        totals.append(checks)
        weight.cache_clear()
    print(sum(totals), 'complete coefficients and zero-quotient blocks')
    count = 0
    for p in (2, 3, 5, 7, 11, 13):
        for b in (p-1, p, p+1, 2*p-1, 2*p, 2*p+1):
            bits = tuple(map(int, '110'*(b-1)+'11'))
            assert exponent(bits, p) == b-b//p
            value = sharp(bits, p)
            if b == p:
                print(p, 'singular pairs at prime', p, 'valuation', b-1,
                      'leading unit', value//p**(b-1))
            count += 1
        mixed = '110'*(p-1)+'011'+'01110'+'110'*(p-1)+'11'
        bits = tuple(map(int, mixed))
        assert list(map(len, groups(bits))) == [p-1, 1, p]
        sharp(bits, p)
        count += 1
        weight.cache_clear()
    print(count, 'long and split-chain witnesses')
    rng = Random(331562)
    count = nonunit = supported = 0
    for p in (2, 3, 5, 7, 11):
        for _ in range(250):
            n = rng.randint(1, 15)
            bits = tuple(rng.randrange(2) for _ in range(n))
            cuts = (0,) + tuple(rng.randrange(5) for _ in range(n-1)) + (0,)
            tops = tuple(a+b+rng.randrange(7) for a, b in zip(cuts, cuts[1:]))
            full = tuple(p*n+(p-1)*t for n, t in zip(tops, bits))
            coarse = 1
            for i, t in enumerate(tops):
                coarse *= weight(t, cuts[i], cuts[i+1])
            fine = cut_sum(full, p, cuts[1:-1])
            d = exponent(bits, p)
            power = 1
            while coarse % (power*p) == 0:
                power *= p
            assert fine % (power*p**d) == 0, (p, bits, cuts)
            if not d and p >= 5:
                assert (fine-coarse) % (power*p**3) == 0
                supported += 1
            count += 1
            nonunit += int(power > 1)
        weight.cache_clear()
    print(count, 'additional blocks,', nonunit, 'nonunit denominators,',
          supported, 'relative cubic comparisons')


if __name__ == '__main__':
    main()
