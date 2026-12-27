"""Check the proposed floors by integer comparisons, without rounding fourth roots."""


def check(n: int) -> None:
    value = n**4 + 4
    assert n**4 < value < (n + 1) ** 4
    m = 2 if n == 1 else n**3
    # n + 1/(m+1) < value^(1/4) <= n + 1/m
    assert (n * (m + 1) + 1) ** 4 < value * (m + 1) ** 4
    assert value * m**4 <= (n * m + 1) ** 4


if __name__ == "__main__":
    for index in range(1, 10_001):
        check(index)
    check(10**100 + 1)
    print("Exact comparisons passed for 1 through 10000 and 10^100 + 1.")
