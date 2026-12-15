#!/usr/bin/env python3
"""Check the Kurkov valuation conjecture and the exact even-index recurrence."""

from math import comb, factorial


def diagonals(stop):
    row = [1]
    yield 1
    for n in range(1, stop + 1):
        next_row = [0, row[-1]]
        for k in range(2, n + 1):
            next_row.append(next_row[-1] + (n - 2) * row[n - k])
        row = next_row
        yield row[-1]


def valuation(value):
    return (value & -value).bit_length() - 1


def expected(n):
    if n % 2:
        return n - n.bit_count()
    return n + {0: -2, 2: -2, 4: -1, 6: 1, 8: -2, 10: -2, 12: -1, 14: 0}[n % 16]


def weight(k, j):
    return comb(k - 1, j) ** 2 * factorial(j) if 0 <= j < k else 0


def gaussian_identity(values, limit):
    phases = ((1, 0), (0, 1), (-1, 0), (0, -1))
    for k in range(1, limit + 1):
        real = imag = 0
        for j in range(k):
            a, b = values[k - j + 1], values[k - j]
            u, v = phases[j % 4]
            c = weight(k, j)
            real += c * (a * u - b * v)
            imag += c * (a * v + b * u)
        assert (real, imag) == (values[k], values[k + 1])


def even_recurrence(values, limit):
    for m in range(2, limit + 1):
        result = sum(
            (-1) ** (s + 1) * values[2 * m - 2 * s]
            * (weight(2 * m - 1, 2 * s - 1) + weight(2 * m - 1, 2 * s)
               + weight(2 * m - 2, 2 * s - 2) + weight(2 * m - 2, 2 * s - 1))
            for s in range(1, m)
        )
        assert result == values[2 * m]


def minimum_period(values):
    for candidate in range(1, len(values) // 2 + 1):
        if values[candidate:] == values[:-candidate]:
            return candidate
    raise AssertionError("no repeated period in the sample")


def main():
    values = list(diagonals(1200))
    assert values[:10] == [1, 1, 1, 2, 8, 56, 640, 10960, 264640, 8581760]
    assert all(valuation(value) == expected(n) for n, value in enumerate(values) if n)
    gaussian_identity(values, 160)
    even_recurrence(values, 80)
    scaled = [values[n] >> (n - 2) for n in range(2, len(values), 2)]
    periods = [minimum_period([a % 2 ** k for a in scaled]) for k in range(1, 9)]
    assert periods == [4, 4, 8, 16, 32, 64, 128, 256]
    assert [a % 8 for a in scaled[:8]] == [1, 2, 0, 7, 1, 2, 4, 7]
    print("Valuations agree through 1,200. Checked 160 Gaussian identities and 79 even recurrences.")
    print("Observed sample periods modulo 2^1 through 2^8:", periods)


if __name__ == "__main__":
    main()
