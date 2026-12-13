"""Check the Cartier-square estimate for the square-weight Euler product."""

from argparse import ArgumentParser


def divisor_cubes(limit):
    totals = [0] * (limit + 1)
    for d in range(1, limit + 1):
        cube = d ** 3
        for k in range(d, limit + 1, d):
            totals[k] += cube
    return totals


def logarithm(p, modulus, sigma):
    coeffs = [0] * len(sigma)
    for j in range(1, len(sigma)):
        if j % p:
            coeffs[j] = sigma[j] * pow(j, -1, modulus) % modulus
        else:
            coeffs[j] = p * p * coeffs[j // p] % modulus
    return coeffs


def square(coeffs, modulus):
    # Allocate enough bits for an entire unreduced coefficient, so the
    # integer product does not carry between neighboring coefficients.
    width = ((len(coeffs) * (modulus - 1) ** 2).bit_length() + 7) // 8
    packed = int.from_bytes(b''.join(c.to_bytes(width, 'little') for c in coeffs), 'little')
    return (packed * packed).to_bytes(2 * len(coeffs) * width, 'little'), width


def scan(p, limit, sigma):
    precision = 0
    power = 1
    while p * power <= limit:
        power *= p
        precision += 1
    modulus = p ** precision
    coeffs = logarithm(p, modulus, sigma)
    series, width = square(coeffs, modulus)
    if limit >= 2 * p:
        for n in [p, 2 * p]:
            direct = sum(coeffs[k] * coeffs[n - k] for k in range(1, n))
            assert (direct - int.from_bytes(series[width*n:width*(n+1)], 'little')) % modulus == 0
    failures = []
    for n in range(p, limit + 1, p):
        k = n // p
        wanted = p
        while k % p == 0:
            k //= p
            wanted *= p
        residual = int.from_bytes(series[width*n:width*(n+1)], 'little') % wanted
        if residual:
            failures.append((n, wanted, residual))
    return failures


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int)
    parser.add_argument('primes', nargs='+', type=int)
    args = parser.parse_args()
    sigma = divisor_cubes(args.limit)
    for prime in args.primes:
        failures = scan(prime, args.limit, sigma)
        print(prime, args.limit, len(failures), failures[:10], flush=True)
