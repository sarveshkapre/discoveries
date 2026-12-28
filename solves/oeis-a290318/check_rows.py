"""Independent exact check via the generating function and its x-derivative."""

from fractions import Fraction
from math import gcd, lcm


def rows(limit):
    # P_n(0)/n! comes from the inverse of log(1+t)/t.
    const = [Fraction(1)]
    falling = [1]
    factorial = 1
    yield [Fraction(1)]
    for n in range(1, limit + 1):
        const.append(sum((-1)**(j + 1) * const[n-j] / (j+1)
                         for j in range(1, n+1)))
        factorial *= n
        # P'_n(x) = n times the falling factorial of degree n-1.
        yield [factorial * const[n]] + [
            Fraction(n * c, j) for j, c in enumerate(falling, 1)]
        falling = [v - (n-1) * u for u, v in zip(falling + [0], [0] + falling)]


def prime(p):
    return p >= 2 and all(p % d for d in range(2, p) if d * d <= p)


def main():
    primes = [p for p in range(2, 402) if prime(p)]
    failures = []
    families = []
    for n, row in enumerate(rows(400)):
        d = lcm(*(x.denominator for x in row))
        c = sum((-1)**j * x for j, x in enumerate(row)).denominator
        assert d % c == 0
        if d != c:
            failures.append((n, d, c))
        for p in primes:
            if n + 1 >= p*p:
                continue
            a, b = divmod(n, p)
            assert (d % p == 0) == (a + b >= p-1)
            if p >= 5 and (3*a - 2) % p == 0 and a + b == p + 1:
                assert row[0].denominator % p == 0 and gcd(c, p) == 1
                families.append((p, n))
    assert failures[0] == (15, 48, 16)
    print("First failure (n, row LCM, A002790)", failures[0])
    print("Failures in rows 0 through 400", len(failures))
    print("Witness pairs (p, n)", sorted(families))


if __name__ == "__main__":
    main()
