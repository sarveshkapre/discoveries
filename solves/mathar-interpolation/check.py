"""Evaluate the original interpolation data by barycentric summation over the rationals."""
from fractions import Fraction
from math import comb
from hashlib import sha256


def term(n):
    # The equally spaced nodes i+1 have barycentric weights proportional to (-1)^i C(n,i).
    # The data are zero at i=0 and one at each of the other nodes.
    weights = [Fraction((-1)**i * comb(n, i), 2*n - 2*i - 1) for i in range(n+1)]
    return Fraction(4**n, 2) * sum(weights[1:]) / sum(weights)


def main():
    values = [term(n) for n in range(151)]
    # SHA-256 of the comma-separated integer terms 0 through 25, no spaces.
    observed = ','.join(map(str,values[:26]))
    assert sha256(observed.encode()).hexdigest() == '7414bc936ec25746243d10fd35b9046ff6cc42fd00499db70f52e4e386263d51'
    assert values[0] == 0
    for n, a in enumerate(values[1:]):
        catalan = comb(2*n, n) // (n+1)
        assert a == 2*4**n - (-1)**n*catalan
    for n in range(3, len(values)):
        assert n*values[n]+2*(1-2*n)*values[n-1]+16*(3-n)*values[n-2]+32*(2*n-7)*values[n-3]==0
    print('26 OEIS terms, 151 exact rational interpolations, 150 Catalan evaluations and 148 recurrence rows passed.')


if __name__ == '__main__':
    main()
