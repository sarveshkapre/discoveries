"""Exact modular checks for the one-digit dilation test."""
from math import comb


SMALL_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29)


def valuation(n, p):
    assert n != 0
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def section_coefficients(p, m, precision, bound):
    """Return the zero-digit section of h^m through the given index."""
    modulus = p**precision
    chosen = [1]
    unit = 1
    exponent = 0
    for j in range(1, p * bound + 1):
        numerator = p * m - 1 + j
        v_num, v_den = valuation(numerator, p), valuation(j, p)
        exponent += v_num - v_den
        unit *= (numerator // p**v_num) * pow(j // p**v_den, -1, modulus)
        unit %= modulus
        if j % p == 0:
            chosen.append(unit * p**exponent % modulus if exponent < precision else 0)
    weights = [(-1)**j * comb(m, j) % modulus for j in range(min(m, bound) + 1)]
    return [
        sum(weights[j] * chosen[n-j] for j in range(min(n, m) + 1)) % modulus
        for n in range(bound + 1)
    ]


def source_coefficients(p, m, precision, bound):
    """Expand the original product one color at a time for small controls."""
    modulus = p**precision
    result = [1] + [0] * bound
    size = 1
    while size <= bound:
        copies = (m * p) if size == 1 else (m * (p-1))
        for _ in range(copies):
            for n in range(size, bound + 1):
                result[n] = (result[n] + result[n-size]) % modulus
        size *= p
    return result


def check_source():
    controls = 0
    for p in (3, 5, 7):
        for m in range(1, 8):
            modulus = p**8
            bound = 18
            source = source_coefficients(p, m, 8, p*bound)
            section = section_coefficients(p, m, 8, bound)
            for n in range(bound + 1):
                recovered = sum(section[j] * source[n-j] for j in range(n + 1))
                assert recovered % modulus == source[p*n]
                controls += 1
    return controls


def check_small_primes():
    results = {("printed", 5): [], ("printed", 6): [], ("p-adic", 5): [], ("p-adic", 6): []}
    for p in SMALL_PRIMES:
        if p >= 5:
            harmonic = sum(pow(a, -2, p**2) for a in range(1, p)) % p**2
            assert harmonic % p == 0 and harmonic != 0
        for m in range(2, 101):
            s = (2 if p == 3 else 3) + 2*valuation(m, p) + valuation(m+1, p)
            precision = s + 1
            coeffs = section_coefficients(p, m, precision, (p-1)*s)
            assert valuation(coeffs[1], p) == s
            assert all(x % p**s == 0 for x in coeffs[1:])
            slope = coeffs[1] // p**s
            assert all(x // p**s == n*slope % p for n,x in enumerate(coeffs) if n)
            for k in (5, 6):
                if s >= valuation(m, 2) + k:
                    results["printed", k].append((p,m))
                if s >= valuation(m, p) + k:
                    results["p-adic", k].append((p,m))
    return results


if __name__ == "__main__":
    print(f"Checked {check_source()} terms against independent Euler-product coefficients.")
    for (exponent, k), matches in check_small_primes().items():
        print(f"{exponent}, k={k}: {matches}")
