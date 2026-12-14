"""Exact polynomial seed and independent initial count for Ulas–Żmija 6.1."""

from functools import cache


@cache
def coefficient(power, degree):
    if power == 0:
        return int(degree == 0)
    if power == 1:
        return int(degree == 1)
    if not degree <= power <= 2 * degree:
        return 0
    return 2 * coefficient(power - 1, degree - 1) - coefficient(power - 2, degree - 1)


def seed(colors):
    first = [coefficient(2 * colors, colors + j) for j in range(colors + 1)]
    second = [
        sum(value * coefficient(2 * colors + i, colors + j)
            for i, value in enumerate(first))
        for j in range(2 * colors + 1)
    ]
    second[0] -= 1
    return second


def count_coefficients(colors, bound):
    output = [1] + [0] * bound
    part = 1
    while part <= bound:
        for _ in range(colors if part > 1 else 2 * colors):
            for n in range(part, bound + 1):
                output[n] += output[n - part]
        part *= 2
    return output


if __name__ == "__main__":
    colors = 15
    polynomial = seed(colors)
    assert polynomial[0] == sum(polynomial) == 0
    assert all(
        value % 2 ** (7 + (j - 1) // 2) == 0
        for j, value in enumerate(polynomial) if j >= 2
    )
    print(polynomial)
    coefficients = count_coefficients(colors, 512)
    assert coefficients[4] - coefficients[1] == 48000
    for n in range(1, 129):
        assert (coefficients[4 * n] - coefficients[n]) % (128 * (n & -n)) == 0
    print("The weighted seed holds, and the original counts confirm the first 128 indices.")
