"""Independent exact checks for Duchon path counts and the iterative witness."""

from fractions import Fraction
from math import comb


def path_count(a: int, b: int, n: int) -> int:
    """Count the weak excursions by their last step."""
    counts = [[0] * (b * n + 1) for _ in range(a * n + 1)]
    counts[0][0] = 1
    for east in range(a * n + 1):
        for north in range(b * n + 1):
            if east == north == 0 or a * north > b * east:
                continue
            if east:
                counts[east][north] += counts[east - 1][north]
            if north:
                counts[east][north] += counts[east][north - 1]
    return counts[-1][-1]


def exponential_coefficients(log_numerators: list[Fraction], exponent: int) -> list[Fraction]:
    """Use the differential equation for exp(exponent * sum B[j] * x^j/j)."""
    coefficients = [Fraction(1)]
    for index in range(1, len(log_numerators)):
        convolution = sum(
            log_numerators[j] * coefficients[index - j] for j in range(1, index + 1)
        )
        coefficients.append(Fraction(exponent, index) * convolution)
    return coefficients


def main() -> None:
    path_counts = [path_count(3, 2, n) for n in range(8)]
    expected = [1, 2, 23, 377, 7229, 151491, 3361598, 77635093]
    assert path_counts == expected
    second_seven = exponential_coefficients([Fraction(x) for x in path_counts], 7)[7]
    difference = second_seven - path_counts[1]
    assert second_seven == Fraction(4425312797, 20)
    assert difference.denominator % 7 != 0
    assert difference.numerator * pow(difference.denominator, -1, 7) % 7 == 2
    checks = 0
    for a, b, prime in [(1, 1, 5), (3, 2, 7), (3, 2, 11), (4, 3, 5)]:
        for c in (-3, -1, 1, 2):
            for s, n, r in ((1, 1, 1), (2, 1, 1), (2, 2, 1), (1, 1, 2)):
                large_n = n * prime**r
                small_n = large_n // prime
                d = a + b
                binomials = [Fraction(comb(d * j, a * j), d) for j in range(s * large_n + 1)]
                large = exponential_coefficients(binomials, c * large_n)[s * large_n]
                small = exponential_coefficients(binomials[: s * small_n + 1], c * small_n)[
                    s * small_n
                ]
                assert large.denominator == small.denominator == 1
                assert (large.numerator - small.numerator) % prime ** (3 * r) == 0
                checks += 1
    print(f"Checked the literal path counts, iterative witness, and {checks} cubic congruences.")


if __name__ == "__main__":
    main()
