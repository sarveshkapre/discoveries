"""Direct in-place sweeps versus negative-binomial coefficients."""
from itertools import product
from math import comb, isqrt


def sweeps(bits):
    m = len(bits) + 1
    v = [1] * m
    for i in range(m - 1):
        for j in range(i + 1, m):
            if bits[j - i - 1]:
                v[j] += v[j - 1]
    return [right - left for left, right in zip(v, v[1:])]


def series(bits):
    positions = [i for i, b in enumerate(bits, 1) if b]
    return [
        sum(comb(n - p + k - 1, k - 1)
            for k, p in enumerate(positions, 1) if p <= n)
        for n in range(1, len(bits) + 1)
    ]


def main():
    valid = invalid = 0
    for length in range(16):
        for bits in product((0, 1), repeat=length):
            separated = not any(x and y for x, y in zip(bits, bits[1:]))
            assert (sweeps(bits) == series(bits)) == separated, bits
            if separated:
                valid += 1
            else:
                invalid += 1
    print(f"Exhaustive through 15 bits: {valid} match, {invalid} fail")
    assert sweeps([1, 1]) == [1, 3] and series([1, 1]) == [1, 2]
    squares = [isqrt(n)**2 == n for n in range(1, 1001)]
    assert sweeps(squares) == series(squares)
    print("First 1000 square-indicator coefficients matched")


if __name__ == "__main__":
    main()
