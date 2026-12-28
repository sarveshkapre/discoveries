"""Direct divisor enumeration and outward-rounded bounds for the limiting mean."""

import sys
from math import isqrt
from pathlib import Path


def preimage_counts(limit):
    # Assign all proper divisors in increasing order, keeping the largest.
    largest = [0] * (2 * limit + 1)
    for d in range(1, limit + 1):
        for k in range(2 * d, 2 * limit + 1, d):
            largest[k] = d
    counts = [0] * (limit + 1)
    for k in range(2, 2 * limit + 1):
        gap = k - largest[k]
        if gap <= limit:
            counts[gap] += 1
    return counts


def primes_through(r):
    sieve = bytearray([1]) * (r + 1)
    for p in range(2, isqrt(r) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes(1 + (r - p*p) // p)
    return (p for p in range(2, r + 1) if sieve[p])


def ceil_div(x, y):
    return (x + y - 1) // y


def bounds(r, scale):
    # residual is the fraction surviving all smaller primes, in units of 1/scale.
    residual_lo = residual_hi = scale
    lo = hi = scale
    for p in primes_through(r):
        lo += residual_lo // (p * (p - 1))
        hi += ceil_div(residual_hi, p * (p - 1))
        residual_lo = residual_lo * (p - 1) // p
        residual_hi = ceil_div(residual_hi * (p - 1), p)
    # Enlarge the remaining prime sum to all integers > r, then telescope.
    return lo, hi + ceil_div(residual_hi, r)


def compare(path, counts):
    index = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        i, value = map(int, line.split())
        index += 1
        if i != index or counts[i] != value:
            raise ArithmeticError((i, value, counts[i]))
        if i == len(counts) - 1:
            print(f"All {i} published entries matched.")
            return
    raise ValueError("Incomplete reference table")


def main():
    counts = preimage_counts(100_000)
    if any(x != 1 for x in counts[1::2]) or counts[6] != 3:
        raise ArithmeticError("Odd fiber or example mismatch")
    print(f"Direct summatory count at 100000 is {sum(counts)}.")
    scale = 10**20
    lo, hi = bounds(5_000_000, scale)
    print(f"Lower and upper numerators over {scale}: {lo}, {hi}.")
    if len(sys.argv) == 2:
        compare(Path(sys.argv[1]), counts)


if __name__ == "__main__":
    main()
