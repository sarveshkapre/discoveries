"""Exact small checks of the companion identities using integer binomials."""
from math import comb
from functools import cache


@cache
def row(N, k):
    # Evaluate the same row three ways, with no modular divisions.
    value = sum(comb(N-1, j)*comb(N+j-1, j)*comb(k, j)
                for j in range(k+1))
    assert value == sum(comb(N-1, j)**2*comb(N+k-j-1, k-j) for j in range(k+1))
    assert value == sum(comb(N+j-1, j)**2*(-1)**(k-j)*comb(N-1, k-j)
                        for j in range(k+1))
    return value


def B(N):
    return sum((-1)**(N+k)*comb(N, k)*comb(N+k, k)**2*row(N, k) for k in range(N+1))


def kernel(N, k):
    return (-1)**(N+k-1)*comb(N-1, k)*comb(N+k, k)**2*row(N, k)


def summand(N, k, j):
    return ((-1)**(N-1+j)*comb(N-1, k)*comb(N+k, k)**2
            * comb(N+j-1, j)**2*comb(N-1, k-j))


def main():
    cases = terms = digits = 0
    for p in (3, 5, 7, 11, 13, 17, 19):
        for N in range(p, 100, p):
            M = N//p
            power = p
            while N % (power*p) == 0:
                power *= p
            modulus = power**2
            cases += 1
            for k in range(N+2):
                q = k//p
                assert (kernel(N, k)-kernel(M, q)) % modulus == 0
                digits += 1
                for j in range(k+1):
                    target = 0 if j % p else summand(M, q, j//p)
                    assert (summand(N, k, j)-target) % modulus == 0
                    terms += 1
    shifted = B(9)-B(1)
    assert shifted == 18063466831218978 and shifted % 5 == 3
    print(cases, "scales,", digits, "digits,", terms, "summands checked.")
    print("Shifted control: B(9)-B(1) =", shifted, "= 3 mod 5.")


if __name__ == "__main__":
    main()
