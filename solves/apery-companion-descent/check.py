"""Exact modular checks for Bala's ordinary A376466 supercongruence."""

from argparse import ArgumentParser
from math import comb


def binomials(n, end, rising, p, modulus, inverses):
    """Return C(n,k) or C(n+k,k) modulo modulus for 0 <= k <= end."""
    unit = 1
    valuation = 0
    values = [1]
    for k in range(1, end + 1):
        numerator = n + k if rising else n - k + 1
        if numerator == 0:
            return values + [0] * (end + 1 - len(values))
        denominator = k
        while numerator % p == 0:
            numerator //= p
            valuation += 1
        while denominator % p == 0:
            denominator //= p
            valuation -= 1
        unit = unit * numerator * inverses[denominator] % modulus
        values.append(unit * pow(p, valuation, modulus) % modulus)
    return values


def convolution(left, right, length, modulus):
    width = (max(1, length * (modulus - 1) ** 2).bit_length() + 7) // 8
    def pack(coeffs):
        return int.from_bytes(b''.join(c.to_bytes(width, 'little') for c in coeffs), 'little')
    product = (pack(left) * pack(right)).to_bytes(width * (len(left) + len(right)), 'little')
    return [int.from_bytes(product[i:i + width], 'little') % modulus
            for i in range(0, width * length, width)]


def evaluate(n, p, modulus):
    if n < 1:
        raise ValueError('the ordinary tower uses positive indices')
    inverses = {k: pow(k, -1, modulus) for k in range(1, n + 1) if k % p}
    falling = binomials(n - 1, n, False, p, modulus, inverses)
    rising = binomials(n - 1, n, True, p, modulus, inverses)
    row = convolution([c * c % modulus for c in falling], rising, n + 1, modulus)
    sums = binomials(n, n, False, p, modulus, inverses)
    factors = [c * c % modulus for c in binomials(n, n, True, p, modulus, inverses)]
    kernel = [(-1) ** (n + k - 1) * falling[k] * factors[k] * row[k] % modulus
              for k in range(n)]
    summands = [(-1) ** (n + k) * sums[k] * factors[k] * row[k] % modulus
                for k in range(n + 1)]
    return kernel, summands


def direct(n):
    return sum((-1) ** (n+k) * comb(n, k) * comb(n+k, k) ** 2
               * sum(comb(n-1, i) ** 2 * comb(n+k-i-1, k-i) for i in range(k+1))
               for k in range(n+1))


def check(p, r, n):
    modulus = p ** (3 * r)
    high, high_terms = evaluate(n * p ** r, p, modulus)
    low, low_terms = evaluate(n * p ** (r - 1), p, modulus)
    if n * p ** r <= 100:
        assert sum(high_terms) % modulus == direct(n * p ** r) % modulus
    assert len(high) == p * len(low)
    digit_failures = [j for j, k in enumerate(high) if (k - low[j//p]) % p ** (2*r)]
    exact_failure = (sum(high_terms) - sum(low_terms)) % modulus
    shell = (sum(high_terms[::p]) - sum(low_terms)) % modulus
    print(p, r, n, len(digit_failures), digit_failures[:12], exact_failure, shell, flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('p', type=int)
    parser.add_argument('r', type=int)
    parser.add_argument('n', type=int, nargs='+')
    args = parser.parse_args()
    print('p r n digit_failures first_digit_failures tower_difference scaled_shell_difference')
    for n in args.n:
        check(args.p, args.r, n)
