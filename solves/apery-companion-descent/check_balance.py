"""Verify the balance criterion on small inputs directly over integers."""
from itertools import product
from math import comb


def test(p, N):
    power = p
    while N % (p*power) == 0:
        power *= p
    mod = power**2
    M = N//p

    def row(n, k):
        return (-1)**k*comb(n-1, k), comb(n+k, k)

    def data(n, k, j):
        return (*row(n, k), *row(n, k-j), comb(n+j-1, j))

    tests = []
    for k in range(N+2):
        for j in range(k+1):
            tests.append((data(N, k, j), None if j % p else data(M, k//p, j//p)))
    # Include nonzero imbalances divisible by exactly the required power.
    families = list(product(range(3), repeat=4))+[(power,0,0,0), (0,power+1,1,0)]
    yes = no = 0
    for (a,b,c,d), m in product(families, range(5)):
        exponents = a,b,c,d,m

        def value(terms):
            if terms is None:
                return 0
            v = 1
            for t, power0 in zip(terms, exponents):
                v = v*pow(t, power0, mod) % mod
            return v

        expected = m >= 2 and (b+d-a-c) % power == 0
        passes = all(value(f) == value(g) for f,g in tests)
        assert passes == expected, (p,N,exponents,passes)
        yes += passes
        no += not passes
    return yes, no


if __name__ == "__main__":
    checks = [test(p,N) for p in (3,5,7,11) for N in range(p, 40, p)]
    print(len(checks), "scales.", sum(x for x,y in checks), "passes and",
          sum(y for x,y in checks), "failures as predicted.")
