"""Exact Taylor check for the one-vanishing-binomial deduction in README.md."""

from fractions import Fraction
from math import factorial, isqrt


def multiply(left, right, degree):
    """Multiply ordinary Taylor coefficients through the requested degree."""
    product = [Fraction(0) for _ in range(degree + 1)]
    for j, first in enumerate(left):
        for k, second in enumerate(right):
            if j + k <= degree:
                product[j + k] += first * second
    return product


def cube(series, degree):
    return multiply(multiply(series, series, degree), series, degree)


def centered_cube(skew, variance):
    derivatives = [Fraction(1), Fraction(0)]
    for _ in range(2, 8):
        derivatives.append(skew * derivatives[-1] + variance * derivatives[-2])
    return cube([x / factorial(k) for k, x in enumerate(derivatives)], 7)


def binomial_residuals(center, variance):
    # Scale t so that the two skew parameters differ by 2. Extract the
    # cube root whose value is zero and whose derivative is 1.
    left = centered_cube(center + 1, variance)
    right = centered_cube(center - 1, variance)
    leading = left[3] - right[3]
    assert leading == variance and leading != 0
    normalized = [(left[k] - right[k]) / leading for k in range(3, 8)]
    root = [Fraction(1)]
    for k in range(1, 5):
        root.append((normalized[k] - cube(root, k)[k]) / 3)
    assert cube(root, 4) == normalized
    # Derivatives of t times the cube root of the normalized series.
    q = [Fraction(0)] + [factorial(k + 1) * x for k, x in enumerate(root)]
    # A difference of two exponentials obeys a second-order recurrence.
    # q[0]=0 and q[1]=1 fix its coefficients from q[2] and q[3].
    a = q[2]
    b = q[3] - a * q[2]
    return q[4] - a * q[3] - b * q[2], q[5] - a * q[4] - b * q[3]


def check():
    # Before scaling, give each skew weight 1 and variance weight 2.
    # The degree-j cube derivative is homogeneous of weight j. Its
    # difference is divisible by both variance and the skew difference:
    # it vanishes at variance zero and when the two skews coincide.
    # Dividing those factors out leaves weight j-3. After substituting
    # center +/- 1, the normalized series coefficient at k has weight at
    # most k, as does the kth coefficient of its unit cube root. Thus
    # the two residuals have weighted degrees at most 3 and 4.
    for center in range(4):
        for variance in (Fraction(1), Fraction(2)):
            fourth, _ = binomial_residuals(center, variance)
            assert 15 * fourth == center * (1 + 40 * variance)

    for center in range(5):
        _, fifth = binomial_residuals(center, Fraction(-1, 40))
        assert -210000 * fifth == 400 * center**4 + 14720 * center**2 + 18549

    for variance in (Fraction(1), Fraction(2), Fraction(3)):
        _, fifth = binomial_residuals(0, variance)
        assert -700 * fifth == 3 * (816 * variance**2 - 844 * variance - 1)

    discriminant = 844**2 + 4 * 816
    assert discriminant == 20**2 * 1789
    assert isqrt(1789) ** 2 < 1789 < (isqrt(1789) + 1) ** 2
    print("Three exact polynomial identities and the nonsquare discriminant verified.")


if __name__ == "__main__":
    check()
