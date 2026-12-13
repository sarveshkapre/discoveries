"""Independent small-prime laws, using a power series in 1-1/u."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys

Q = 2**60
R = 2**112

def bounds(u, v, L):
    # z=(u-v)/u.  log(u/v)=sum z^k/k with 0 <= z <= 1/2.
    if not v <= u <= 2*v:
        raise ArithmeticError("outside expansion")
    low, high = 0, 0
    x = y = R
    for i in range(1, 65):
        x = (x * (u-v)) // u
        y = -((-y * (u-v)) // u)
        low += x // i
        high += -((-y) // i)
    # sum_{i>64} z^i / i <= z^64.
    high += y
    return (L*low) // R, -((-L*high) // R)

def small_prime(t):
    return all(t%d for d in range(2, isqrt(t)+1))

def weights(p, L):
    # Conditional on a given k, use the two fractions
    # p sqrt(p)/(p sqrt(p)+1) and 1/(p sqrt(p)+1) separately.
    x = isqrt(p * R * R)
    den = p*x + R
    left = Fraction(p*x, den)
    right = Fraction(R, den+p)
    k = 0
    while p**k < 2**55:
        geom = Fraction(p-1, p**(k+1))
        for j, factor in enumerate([left, right]):
            t = p**(2*k+3*j)
            lo, hi = bounds(t*p - 1, t*(p-1), L)
            yield int(Q*factor*geom), lo, hi
        k += 1

def main():
    L = int(sys.argv[1])
    if L < 300000 or L > 90000000 or L%30:
        raise ValueError("invalid scale")
    B, U = bounds(2, 1, L)
    if U != B+1:
        raise ArithmeticError("unresolved threshold")
    with Path(sys.argv[2]).open("w", encoding="ascii") as stream:
        print(L, B, file=stream)
        for p in range(2, 10001):
            if not small_prime(p):
                continue
            rows = list(weights(p, L))
            print(p, len(rows), file=stream)
            for row in rows:
                print(*row, file=stream)

if __name__ == "__main__":
    main()
